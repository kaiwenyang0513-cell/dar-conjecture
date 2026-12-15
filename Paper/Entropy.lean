module

public import Paper.LogDensity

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

/-! ## Section 2. The two Jensen bounds

We integrate supporting affine inequalities for log q and x log x.
In particular the argument proves integrability of q log q without
assuming that q is bounded away from zero on its support. -/

section supporting
variable {u V : ℝ}
theorem xlogx (hu : 0 ≤ u) (hV : 0 < V) :
    (1-Real.log V)*u - V⁻¹ ≤ u*Real.log u := by
  rcases hu.eq_or_lt with h|h
  · rw [← h,mul_zero,zero_mul,zero_sub]
    exact neg_nonpos.mpr (inv_pos.mpr hV).le
  have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos hV h))
  rw [Real.log_inv,Real.log_mul hV.ne' h.ne',mul_inv] at hh
  have hm := mul_le_mul_of_nonneg_right hh h.le
  rw [sub_mul,inv_mul_cancel_right₀ h.ne',one_mul] at hm
  linarith

omit [FiniteDimensional ℝ X] [BorelSpace X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup X] [μ.IsAddHaarMeasure] in
theorem integral_between {l f u : X → ℝ} (hl : Integrable l μ) (hu : Integrable u μ)
    (hf : Measurable f) (h₁ : ∀ x, l x ≤ f x) (h₂ : ∀ x, f x ≤ u x) :
    Integrable f μ := by
  refine (hl.norm.add hu.norm).mono' hf.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply,Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith only [h₁ x,neg_abs_le (l x),abs_nonneg (u x)],
    by linarith only [h₂ x,le_abs_self (u x),abs_nonneg (l x)]⟩

variable {f : X → ℝ}

theorem entropy (μ : Measure X) [μ.IsAddHaarMeasure] (hk : Solid K)
    (hf : Measurable f) (hn : ∀ x, 0 ≤ f x) (hs : ∀ x ∉ K, f x = 0)
    (hi : Integrable f μ) (hm : (∫ x, f x ∂μ) = 1)
    (hb : ∀ L : X →L[ℝ] ℝ, Integrable (fun x => f x*L x) μ ∧ (∫ x, f x*L x ∂μ) = 0)
    (h₀ : (0:X) ∈ interior {x | 0 < f x})
    (hc : ConcaveOn ℝ {x | 0 < f x} (fun x => Real.log (f x))) :
    -Real.log (μ.real K) ≤ ∫ x, f x*Real.log (f x) ∂μ ∧
    (∫ x, f x*Real.log (f x) ∂μ) ≤ Real.log (f 0) := by
  let V := μ.real K
  have hV : 0 < V := hk.pos μ
  let e := fun x => f x*Real.log (f x)
  let l := fun x => (1-Real.log V)*f x - K.indicator (fun _ => V⁻¹) x
  obtain ⟨L,hL⟩ := concave_support hc h₀
  let u := fun x => f x*Real.log (f 0) + f x*L x
  have hiK : Integrable (K.indicator (fun _ => V⁻¹)) μ :=
    (integrable_indicator_iff hk.compact.measurableSet).mpr
      (continuous_const.continuousOn.integrableOn_compact hk.compact)
  have h₁ : Integrable l μ := (hi.const_mul _).sub hiK
  have h₂ : Integrable u μ := (hi.mul_const _).add (hb L).1
  have hl (x : X) : l x ≤ e x := by
    unfold l e
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      exact xlogx (hn x) hV
    simp [hs x hx,indicator_of_notMem hx]
  have hu (x : X) : e x ≤ u x := by
    rcases (hn x).eq_or_lt with hx|hx
    · simp [e,u,← hx]
    unfold e u
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hL x hx) hx.le
  have he := integral_between h₁ h₂ (hf.mul hf.log) hl hu
  have hl' : (∫ x, l x ∂μ) = -Real.log V := by
    unfold l
    rw [integral_sub (hi.const_mul _) hiK,integral_const_mul,hm,
      integral_indicator hk.compact.measurableSet,setIntegral_const,smul_eq_mul,
      mul_inv_cancel₀ hV.ne']
    ring
  have hu' : (∫ x, u x ∂μ) = Real.log (f 0) := by
    unfold u
    rw [integral_add (hi.mul_const _) (hb L).1,integral_mul_const,hm,(hb L).2,one_mul,add_zero]
  exact ⟨hl'.symm.trans_le (integral_mono h₁ he hl),(integral_mono he h₂ hu).trans_eq hu'⟩

end supporting

namespace SectionSpace
variable {N : ℕ} [NeZero N] [Nontrivial X]

theorem jensen (hN : 5 ≤ N) (hd : Window D) :
    -Real.log (volume.real (scaleN N • D)) ≤ ∫ y, q N D y*Real.log (q N D y) ∧
    (∫ y, q N D y*Real.log (q N D y)) ≤ Real.log (q N D 0) :=
  entropy volume (hd.smul (scale_pos N)).toSolid (q_meas N hd.compact)
    (q_nonneg N D) (fun _ => q_off N hd.convex) (probability N hd).1 (probability N hd).2
    (centered N hd) (zero_interior N hd) (log_concave hN hd)

theorem density_lower (hN : 5 ≤ N) (hd : Window D) :
    (scaleN N ^ d * volume.real D)⁻¹ ≤ q N D 0 := by
  have h := (jensen hN hd).1.trans (jensen hN hd).2
  rw [← Real.log_inv,scaled_volume volume D (scale_pos N).le] at h
  exact (Real.log_le_log_iff (inv_pos.mpr (mul_pos (pow_pos (scale_pos N) _) (hd.pos _)))
    (q_zero_pos N hd)).mp h

end SectionSpace

end Paper
end
