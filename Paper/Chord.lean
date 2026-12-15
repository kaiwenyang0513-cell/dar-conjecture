module

public import Paper.LogMass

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

/-! ## The affine chord in logarithmic coordinates -/

/-- Subtract the chord, then reflect the nearer endpoint about a
point attaining a negative minimum. The midpoint inequality rules out such a minimum. -/
theorem chord {l r k c : ℝ} {F : ℝ → ℝ} (hl : F l = c+k*l) (hr : F r = c+k*r)
    (hc : ContinuousOn F (Icc l r))
    (hm : ∀ x ∈ Icc l r, ∀ y ∈ Icc l r, x < y → F x + F y ≤ 2*F ((x+y)/2))
    {t : ℝ} (ht : t ∈ Icc l r) : c+k*t ≤ F t := by
  let G := fun x => F x - (c+k*x)
  have hg : ContinuousOn G (Icc l r) :=
    hc.sub (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
  obtain ⟨x,hx,h₀⟩ := isCompact_Icc.exists_isMinOn ⟨t,ht⟩ hg
  have hge : 0 ≤ G x := by
    by_contra! hn
    unfold G at hn
    have lt : l < x := hx.1.lt_of_ne (fun e => by subst x;linarith)
    have gt : x < r := hx.2.lt_of_ne (fun e => by subst x;linarith)
    rcases le_total (2*x) (l+r) with h | h
    · have h₁ : 2*x-l ∈ Icc l r := ⟨by linarith,by linarith⟩
      have hh : G x ≤ G (2*x-l) := h₀ h₁
      have hw := hm l ⟨le_rfl,ht.1.trans ht.2⟩ (2*x-l) h₁ (by linarith)
      rw [show (l+(2*x-l))/2 = x by ring] at hw
      unfold G at hh
      linarith
    have h₁ : 2*x-r ∈ Icc l r := ⟨by linarith,by linarith⟩
    have hh : G x ≤ G (2*x-r) := h₀ h₁
    have hw := hm (2*x-r) h₁ r ⟨ht.1.trans ht.2,le_rfl⟩ (by linarith)
    rw [show (2*x-r+r)/2 = x by ring] at hw
    unfold G at hh
    linarith
  exact sub_nonneg.mp (hge.trans (h₀ ht))

theorem symmetric_chord {l : ℝ} {F : ℝ → ℝ} (hl : l < 0) (he : F l+F (-l) = 2*F 0)
    (hc : ContinuousOn F (Icc l (-l)))
    (hm : ∀ x ∈ Icc l (-l), ∀ y ∈ Icc l (-l), x < y → F x + F y ≤ 2*F ((x+y)/2)) :
    ∃ k : ℝ, ∀ t ∈ Icc l (-l), F t = F 0 + k*t := by
  let k := (F l-F 0)/l
  have h₁ : F l = F 0 + k*l := by rw [show k*l = _ from div_mul_cancel₀ _ hl.ne,add_sub_cancel]
  have h₂ : F (-l) = F 0+k*(-l) := by linarith
  refine ⟨k,fun t ht => ?_⟩
  have h₃ := chord h₁ h₂ hc hm ht
  have ht' : -t ∈ Icc l (-l) := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have h₄ := chord h₁ h₂ hc hm ht'
  have h₅ : F t + F (-t) ≤ 2*F 0 := by
    rcases lt_trichotomy t (-t) with h|h|h
    · simpa using hm t ht (-t) ht' h
    · have hz : t = 0 := by linarith
      rw [hz,neg_zero,two_mul]
    simpa only [neg_add_cancel,zero_div,add_comm (F (-t))] using hm (-t) ht' t ht h
  linarith

variable [Nontrivial X]

theorem affine_log (H : TheoremB) (hr : r ∈ Ioo (0:ℝ) 1)
    (ha : A.Good r) (hb : A.Good r⁻¹) (he : A.mass r*A.mass r⁻¹ = A.mass 1^2) :
    ∃ k : ℝ, ∀ t ∈ Icc (log r) (-log r), A.onLog t = A.onLog 0 + k*t := by
  have h₁ : A.Good (exp (log r)) := by rwa [exp_log hr.1]
  have h₂ : A.Good (exp (-log r)) := by rwa [exp_neg,exp_log hr.1]
  have hg {t} (ht : t ∈ Icc (log r) (-log r)) : A.Good (exp t) :=
    interval h₁ h₂ ⟨exp_le_exp.mpr ht.1,exp_le_exp.mpr ht.2⟩
  have h₃ := congrArg log he
  rw [log_mul ha.pos.ne' hb.pos.ne',log_pow,Nat.cast_ofNat] at h₃
  apply symmetric_chord (log_neg hr.1 hr.2) _ (log_cont h₁ h₂)
  · intro x hx y hy hxy
    exact midpoint H (around ha hb hr.2) (hg hx) (hg hy) hxy
  simpa only [onLog,exp_neg,exp_zero,exp_log hr.1] using h₃

theorem initial_power (H : TheoremB) (hr : r ∈ Ioo (0:ℝ) 1)
    (ha : A.Good r) (hb : A.Good r⁻¹) (hp : Pair (1+r) (A.body r) (r • A.body r⁻¹)) :
    ∃ k : ℝ, ∀ t ∈ Icc r r⁻¹, A.mass t = A.mass 1*t^k := by
  have he := (geometric_equation (around ha hb hr.2) ha hb hr
    (z:=1) (mul_one _).symm (mul_inv_cancel₀ hr.1.ne').symm).mp hp
  obtain ⟨k,hk⟩ := affine_log H hr ha hb he
  refine ⟨k,fun t ht => ?_⟩
  have ht₀ := hr.1.trans_le ht.1
  have h := hk (log t) ⟨log_le_log hr.1 ht.1,by rw [← log_inv];exact log_le_log ht₀ ht.2⟩
  simp only [onLog,exp_log ht₀,exp_zero] at h
  rw [← exp_log (interval ha hb ht).pos,h,exp_add,exp_log A.at_one.pos,
    rpow_def_of_pos ht₀,mul_comm k]

end Pencil

end Equality

end Paper
end
