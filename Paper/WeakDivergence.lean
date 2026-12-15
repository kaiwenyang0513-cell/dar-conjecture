module

public import Paper.Friedrichs

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Blur
open Quadratic Bochner Metric ContinuousLinearMap
open scoped Convolution ContDiff
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {f g : X → Y} {x v : X} {r : ℝ} {n : ℕ} {K U : Set X}

/-! ## Testing a distributional equation with a translated mollifier -/

variable {I : Type*} [Fintype I] {e : I → X} {G : I → X → Y}

def Weak (μ : Measure X) (e : I → X) (U : Set X) (G : I → X → Y) :=
  ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∑ i, ∫ x, part (e i) φ x • G i x ∂μ = 0

omit [FiniteDimensional ℝ X] [CompleteSpace Y] [BorelSpace X]
    [μ.IsAddHaarMeasure] in
theorem Weak.restrict (h : Weak μ e U G) {H : I → X → Y} (hi : K ⊆ U)
    (he : ∀ i, EqOn (H i) (G i) K) : Weak μ e K H := by
  intro φ hφ hc hk
  rw [← h φ hφ hc (hk.trans hi)]
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
  filter_upwards with x
  by_cases hx : x ∈ K
  · rw [he i hx]
  have hh : x ∉ tsupport (part (e i) φ) := fun h' =>
    hx (hk (tsupport_fderiv_apply_subset ℝ (f:=φ) (e i) h'))
  rw [image_eq_zero_of_notMem_tsupport hh,zero_smul,zero_smul]

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem interior_margin (hK : IsCompact K) (hU : IsOpen U) (hi : K ⊆ U) :
    ∀ᶠ n in atTop, ∀ x ∈ K, ∀ᶠ y in 𝓝 x, closedBall y (radius n) ⊆ U := by
  obtain ⟨δ,hδ,hd⟩ := hK.exists_cthickening_subset_open hU hi
  filter_upwards [shrink.eventually (gt_mem_nhds (half_pos hδ))] with n hn x hx
  filter_upwards [ball_mem_nhds x (half_pos hδ)] with y hy
  intro z hz
  rw [mem_ball] at hy
  rw [mem_closedBall] at hz
  exact hd (mem_cthickening_of_dist_le z x δ K hx ((dist_triangle _ y _).trans (by linarith)))

variable [HasContDiffBump X]

theorem test_support (μ : Measure X) [μ.IsAddHaarMeasure] (n : ℕ) (x : X) :
    tsupport (fun y => mollifier μ n (x-y)) ⊆ closedBall x (radius n) := by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  have hh := supported μ n (subset_closure (show x-y ∈ Function.support (mollifier μ n) from hy))
  rw [mem_closedBall,dist_zero_right,← dist_eq_norm,dist_comm] at hh
  exact hh

omit [FiniteDimensional ℝ X] [BorelSpace X] in
theorem test_rate (μ : Measure X) [μ.IsAddHaarMeasure] (n : ℕ) (x v y : X) :
    part v (fun z => mollifier μ n (x-z)) y = -part v (mollifier μ n) (x-y) := by
  have hh : HasFDerivAt (fun z => x-z) (-(ContinuousLinearMap.id ℝ X)) y :=
    (hasFDerivAt_id y).const_sub x
  have he := ((smooth μ n).differentiable (by simp) _).hasFDerivAt.comp y hh
  change fderiv ℝ (mollifier μ n ∘ (fun z => x-z)) y v = _
  rw [he.fderiv,comp_apply,_root_.neg_apply,id_apply,map_neg]
  rfl

omit [CompleteSpace Y] in
theorem Weak.mixed (h : Weak μ e U G) (hg : ∀ i, MemLp (G i) 2 μ)
    (hi : closedBall x (radius n) ⊆ U) :
    ∑ i, part (e i) (mix μ n (G i)) x = 0 := by
  have hh := h _ ((smooth μ n).comp (contDiff_const.sub contDiff_id))
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x (radius n))
      (subset_closure.trans (test_support μ n x))) ((test_support μ n x).trans hi)
  change ∑ i, ∫ z, part (e i) (fun z => mollifier μ n (x-z)) z • G i z ∂μ = 0 at hh
  simp only [test_rate,neg_smul,integral_neg,Finset.sum_neg_distrib,neg_eq_zero] at hh
  simp_rw [fun i => derivative_swap (hg i)]
  exact hh

end Blur
end Paper
end
