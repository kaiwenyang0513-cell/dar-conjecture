module

public import Paper.Mollifier
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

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

namespace Plane

/-! ## The angular curvature inequality for the smooth approximants -/

open Real

theorem second_at_min {f g : ℝ → ℝ} {a r : ℝ} (hr : 0 < r)
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : HasDerivAt g a 0) (hz : g 0 = 0)
    (h : ∀ x ∈ Ioo 0 r, f 0 ≤ f x) : 0 ≤ a := by
  by_contra! ha
  have hn : ∀ᶠ x in 𝓝[>] (0:ℝ), g x < 0 := by
    filter_upwards [hg.tendsto_slope_zero_right.eventually (gt_mem_nhds ha),
      self_mem_nhdsWithin] with x hx hx'
    rw [zero_add,hz,sub_zero,smul_eq_mul,inv_mul_lt_iff₀ (show 0 < x from hx'),mul_zero] at hx
    exact hx
  obtain ⟨δ,hδ,hδ'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hn
  obtain ⟨x,hx⟩ := exists_between (lt_min hr hδ)
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  obtain ⟨c,hh,he⟩ := exists_hasDerivAt_eq_slope f g hx.1 hc.continuousOn (fun t _ => hf t)
  have hc' : g c < 0 := hδ' ⟨hh.1,hh.2.trans (lt_min_iff.mp hx.2).2⟩
  rw [he,sub_zero] at hc'
  exact hc'.not_ge (div_nonneg (sub_nonneg.mpr (h x ⟨hx.1,(lt_min_iff.mp hx.2).1⟩)) hx.1.le)

variable {b : ℝ → ℝ}

theorem c2_diff (hb : ContDiff ℝ 2 b) :
    Differentiable ℝ b ∧ Differentiable ℝ (deriv b) :=
  ⟨hb.differentiable (by decide),(ContDiff.deriv' (n:=1) hb).differentiable (by decide)⟩

theorem CircularConvex.curvature (h : CircularConvex b) (hb : ContDiff ℝ 2 b) (θ : ℝ) :
    0 ≤ deriv (deriv b) θ + b θ := by
  obtain ⟨hd,hd'⟩ := c2_diff hb
  let f := fun t => b (θ-t) + b (θ+t) - 2*cos t*b θ
  let g := fun t => -(deriv b (θ-t)) + deriv b (θ+t) + 2*sin t*b θ
  have hf (t : ℝ) : HasDerivAt f (g t) t := by
    have h1 := (hd (θ-t)).hasDerivAt.comp t ((hasDerivAt_id' t).const_sub θ)
    have h2 := (hd (θ+t)).hasDerivAt.comp t ((hasDerivAt_id' t).const_add θ)
    convert (h1.add h2).sub (((hasDerivAt_cos t).const_mul 2).mul_const (b θ)) using 1
    · rfl
    unfold g
    ring
  have hg : HasDerivAt g (2*(deriv (deriv b) θ + b θ)) 0 := by
    have h1 := (hd' (θ-0)).hasDerivAt.comp 0 ((hasDerivAt_id' (0:ℝ)).const_sub θ)
    have h2 := (hd' (θ+0)).hasDerivAt.comp 0 ((hasDerivAt_id' (0:ℝ)).const_add θ)
    convert (h1.neg.add h2).add (((hasDerivAt_sin 0).const_mul 2).mul_const (b θ)) using 1
    · rfl
    rw [sub_zero,add_zero,cos_zero]
    ring
  have hm : ∀ x ∈ Ioo 0 (π/2), f 0 ≤ f x := by
    intro x hx
    simp only [f,sub_zero,add_zero,cos_zero]
    linarith only [h θ x hx]
  have ht := second_at_min (half_pos pi_pos) hf hg (by simp [g]) hm
  linarith

theorem smooth_curvature (h : CircularConvex b) (hb : Continuous b) (n : ℕ) (θ : ℝ) :
    0 ≤ deriv (deriv (smooth n b)) θ + smooth n b θ :=
  (h.smooth hb n).curvature (smooth_C2 n hb) θ

end Plane

end Paper
end
