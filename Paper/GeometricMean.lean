module

public import Paper.TransportConstraints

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

open ConvexVol.Radial Metric SupportSets CutFamily

namespace Equality
open Scalar Real
variable {s r t : ℝ} {f g : X → ℝ} {P Q : Set X}

open ConvexVol.Pencil
namespace Pencil
variable {A : Pencil X} {a b z q : ℝ} {x u : X}

/-! ## Sum and intersection at the geometric mean of two parameters -/

section
omit [BorelSpace X] [MeasurableSpace X]

omit [FiniteDimensional ℝ X] in
theorem middle (ha : A.Good a) (hb : A.Good b) (hq : q ∈ Ioo (0:ℝ) 1)
    (h₁ : a = q*z) (h₂ : z = q*b) : A.Good z := by
  have hz : 0 < z := (mul_pos hq.1 hb.1).trans_eq h₂.symm
  exact interval ha hb ⟨h₁.trans_le (mul_le_of_le_one_left hz.le hq.2.le),
    h₂.trans_le (mul_le_of_le_one_left hb.1.le hq.2.le)⟩

theorem geometric_sum (ha : A.Good a) (hb : A.Good b) (hq : q ∈ Ioo (0:ℝ) 1)
    (h₁ : a = q*z) (h₂ : z = q*b) :
    A.body a + q • A.body b = (1+q) • A.body z := by
  have hz := middle ha hb hq h₁ h₂
  apply (ha.rep.sum (hb.rep.scale hq.1.le)).unique
  have hp := hz.rep.scale (add_pos zero_lt_one hq.1).le
  convert hp using 1
  funext u
  simp only [line,h₁,h₂]
  ring

theorem geometric_inter (h : 1 ∈ interior A.domain)
    (hb : A.Good b) (hq : q ∈ Ioo (0:ℝ) 1)
    (h₁ : a = q*z) (h₂ : z = q*b) :
    A.body a ∩ q • A.body b = q • A.body z := by
  ext x
  rw [mem_inter_iff,mem_smul_set_iff_inv_smul_mem₀ hq.1.ne',
    mem_smul_set_iff_inv_smul_mem₀ hq.1.ne']
  constructor
  · rintro ⟨hx,hy⟩
    apply listed h
    rintro u (hu|hu)
    · simpa only [line,hu.2,mul_zero,add_zero] using (show ⟪u,q⁻¹ • x⟫ ≤ A.line b u from hy u)
    rw [real_inner_smul_right,inv_mul_le_iff₀ hq.1]
    simpa only [line,hu.2,zero_add,h₁,mul_assoc] using (show ⟪u,x⟫ ≤ A.line a u from hx u)
  intro hx
  constructor
  · intro u
    have hm : ⟪u,q⁻¹ • x⟫ ≤ A.line z u := hx u
    rw [real_inner_smul_right,inv_mul_le_iff₀ hq.1] at hm
    apply hm.trans
    rw [line,line,h₁,mul_add,mul_assoc]
    exact add_le_add (mul_le_of_le_one_left (A.g_nonneg _) hq.2.le) le_rfl
  intro u
  apply (show ⟪u,q⁻¹ • x⟫ ≤ A.line z u from hx u).trans
  rw [line,line,h₂]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left hb.1.le hq.2.le) (A.f_nonneg _))

end

def mass (A : Pencil X) (t : ℝ) := psi volume (A.body t)

theorem Good.pos (h : A.Good t) : 0 < A.mass t := psi_pos volume h.window

theorem factor (hq : 0 < q) (hz : A.Good z) :
    psi volume ((1+q) • A.body z)^(1+q) * psi volume (q • A.body z)^(2-(1+q)) =
      coeff (1+q)^d * A.mass z ^ 2 * q^d := by
  have hs := add_pos zero_lt_one hq
  have he := interval_value (lt_add_of_pos_right (1:ℝ) hq) hq zero_lt_one (by ring)
  rw [add_comm q 1,mul_one] at he
  change _ = coeff (1+q)^d * psi volume (A.body z) ^ 2 * q^d
  rw [Tilt.scale volume _ hs,Tilt.scale volume _ hq,
    mul_rpow (pow_pos hs _).le (Tilt.nonneg _ _),mul_rpow (pow_pos hq _).le (Tilt.nonneg _ _),
    mul_mul_mul_comm,← rpow_add (psi_pos volume hz.window),add_sub_cancel,
    rpow_two,← rpow_natCast_mul hs.le,← rpow_natCast_mul hq.le,mul_comm (d:ℝ),
    mul_comm (d:ℝ),rpow_mul_natCast hs.le,rpow_mul_natCast hq.le,← mul_pow,he,mul_pow]
  ring

theorem geometric_equation (h : 1 ∈ interior A.domain)
    (ha : A.Good a) (hb : A.Good b) (hq : q ∈ Ioo (0:ℝ) 1)
    (h₁ : a = q*z) (h₂ : z = q*b) :
    Pair (1+q) (A.body a) (q • A.body b) ↔ A.mass a * A.mass b = A.mass z^2 := by
  have hz := middle ha hb hq h₁ h₂
  have hs : 1+q ∈ Ioo (1:ℝ) 2 := ⟨lt_add_of_pos_right _ hq.1,by linarith [hq.2]⟩
  have hp := pow_pos (coeff_pos hs.1) d
  have hq' := pow_pos hq.1 d
  constructor
  · intro hc
    have he := hc.exact_value
    rw [geometric_sum ha hb hq h₁ h₂,geometric_inter h hb hq h₁ h₂,
      factor hq.1 hz,Tilt.scale volume _ hq.1] at he
    apply mul_left_cancel₀ (mul_pos hp hq').ne'
    simp only [mass] at *
    linear_combination -he
  intro he
  refine ⟨ha.window,hb.window.smul hq.1,hs,?_⟩
  rw [geometric_sum ha hb hq h₁ h₂,geometric_inter h hb hq h₁ h₂,
    factor hq.1 hz,Tilt.scale volume _ hq.1,← he]
  unfold mass
  ring

theorem geometric_bound [Nontrivial X] (H : TheoremB) (h : 1 ∈ interior A.domain)
    (ha : A.Good a) (hb : A.Good b) (hq : q ∈ Ioo (0:ℝ) 1)
    (h₁ : a = q*z) (h₂ : z = q*b) : A.mass a * A.mass b ≤ A.mass z^2 := by
  have hz := middle ha hb hq h₁ h₂
  have hs : 1+q ∈ Ioo (1:ℝ) 2 := ⟨lt_add_of_pos_right _ hq.1,by linarith [hq.2]⟩
  have hc := fixed H (Module.finrank_pos (R:=ℝ) (M:=X)).ne' ha.window (hb.window.smul hq.1) hs
  rw [Fixed,geometric_sum ha hb hq h₁ h₂,geometric_inter h hb hq h₁ h₂,
    factor hq.1 hz,Tilt.scale volume _ hq.1] at hc
  apply le_of_mul_le_mul_left _ (mul_pos (pow_pos (coeff_pos hs.1) d) (pow_pos hq.1 d))
  simp only [mass] at *
  linear_combination hc

end Pencil

end Equality

end Paper
end
