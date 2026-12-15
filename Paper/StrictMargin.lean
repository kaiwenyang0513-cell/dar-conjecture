module

public import Paper.SharpScale
public import Paper.Comparison

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {K L D : Set X} {μ : Measure X} [μ.IsAddHaarMeasure]

local notation "d" => Module.finrank ℝ X

namespace Growth
open Scalar Real
variable {s a b c p q L₁ A B C J δ γ t : ℝ} {n l : ℕ}

/-! ## The strict margin on each marked face -/

open Label Label.Side
variable {m : ℕ} {N : ℕ} [NeZero N] {U : Rotation X N}

def adjust (F : Family X m) (a b : ℝ) : Family X m :=
  fun i => ((F i).1,(F i).2.1 + a,(F i).2.2 + b)

section
omit [FiniteDimensional ℝ X] [BorelSpace X] [MeasurableSpace X]

theorem adjust_factor (F : Family X m) (s a b : ℝ) (o : Side) (x : X) :
    value s o (adjust F a b) x = exp (power s o * shift a b o) * value s o F x := by
  rw [value,value,Finset.mul₀_sup' (exp_pos _).le]
  apply Finset.sup'_congr _ rfl
  intro i _
  rw [← exp_add]
  apply congrArg exp
  unfold logValue adjust
  cases o <;> simp only [shift] <;> ring

def tune (s z : ℝ) (F : Family X m) := adjust F 0 (log z/(s-1))

theorem tune_left (F : Family X m) (s z : ℝ) (x : X) :
    value s left (tune s z F) x = value s left F x := by
  rw [tune,adjust_factor,shift,mul_zero,exp_zero,one_mul]

theorem tune_right (F : Family X m) (hs : 1 < s) {z : ℝ} (hz : 0 < z) (x : X) :
    value s right (tune s z F) x = z*value s right F x := by
  rw [tune,adjust_factor,shift,power,mul_div_cancel₀ _ (sub_pos.mpr hs).ne',exp_log hz]

theorem tune_total (F : Family X m) (hs : 1 < s) {z : ℝ} (hz : 0 < z) (x : X) :
    value s total (tune s z F) x = z^(1/s)*value s total F x := by
  rw [tune,adjust_factor,shift,power,zero_add,rpow_def_of_pos hz]
  congr 2
  have hr := sub_pos.mpr hs
  have hp := zero_lt_one.trans hs
  field_simp

end

omit [FiniteDimensional ℝ X] [BorelSpace X] in
theorem compare_scales {O : Set X} {νP νQ νS : Measure X}
    (h : Compare s p q L₁ 0 O νP νQ νS) (hs : 1 < s) (hl : 0 ≤ L₁) (F : Family X m)
    (hJ : J ≤ ∫ x in O, value s left F x ∂νP) :
    Scales s ((∫ x, value s left F x ∂νP)/p-L₁*J)
      ((∫ x, value s right F x ∂νQ)/q) (∫ x, value s total F x ∂νS) := by
  intro z hz
  have hi := h.integrals (tune s z F)
  simp only [tune_left,tune_right _ hs hz,tune_total _ hs hz,integral_const_mul,
    div_eq_mul_inv] at hi
  simp only [div_eq_mul_inv]
  linarith only [hi,mul_le_mul_of_nonneg_left hJ hl]

theorem strict_margin (H : Extremal U s K L) (hb : 0 < B) (hc : 0 < C) (hj : 0 < J)
    (h : Scales s (A/p₀ s K L-L₀ s K L*J) (B/q₀ s K L) C) :
    exp ((2-s)*margin s K L) ≤ coeff s^(d-1) * A*B / (C^s * J^(2-s)) := by
  obtain ⟨hp,hq,hl⟩ := pos_coefficients H.exponent H.windows.1 H.windows.2
  have h₀ := sub_pos.mpr H.exponent.2
  have h₁ := ratio_pos volume H.exponent.1 H.windows.1 H.windows.2
  have he := margin_ratio H.exponent hp hq hl hb hc hj h (d-1)
  rw [ratio_identity ((by decide : 0 < 3).trans_le H.dim).ne' H.exponent
    H.windows.1 H.windows.2] at he
  rw [margin,mul_inv_cancel_left₀ h₀.ne',exp_log (inv_pos.mpr h₁)]
  exact he

end Growth

end Paper
end
