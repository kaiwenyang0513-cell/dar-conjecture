module

public import Paper.ConvolutionSquare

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

variable [HasContDiffBump X]

/-! ## Mean square convergence on continuous data -/

theorem pointwise (hf : Continuous f) (μ : Measure X) [μ.IsAddHaarMeasure] (x : X) :
    Tendsto (fun n => mix μ n f x) atTop (𝓝 (f x)) := by
  have hh : Tendsto (fun n => Function.support (mollifier μ n)) atTop (𝓝 0).smallSets := by
    rw [tendsto_smallSets_iff]
    intro U hU
    obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hU
    filter_upwards [shrink.eventually (gt_mem_nhds hε)] with n hn
    exact subset_closure.trans ((supported μ n).trans ((closedBall_subset_ball hn).trans he))
  exact convolution_tendsto_right (g:=fun _ => f) (Eventually.of_forall (nonneg μ))
    (Eventually.of_forall (mass_one μ)) hh (Eventually.of_forall fun _ => hf.aestronglyMeasurable)
    ((hf.tendsto x).comp tendsto_snd) tendsto_const_nhds

omit [CompleteSpace Y] in
theorem uniform_bound (μ : Measure X) [μ.IsAddHaarMeasure] (M : ℝ) (hf : ∀ x, ‖f x‖ ≤ M)
    (n : ℕ) (x : X) : ‖mix μ n f x‖ ≤ M := by
  rw [formula]
  have hi := (smooth μ n).continuous.integrable_of_hasCompactSupport (μ:=μ) (compact μ n)
  refine (norm_integral_le_of_norm_le (hi.mul_const M) ?_).trans ?_
  · filter_upwards with y
    rw [norm_smul,Real.norm_of_nonneg (nonneg μ n y)]
    exact mul_le_mul_of_nonneg_left (hf _) (nonneg _ _ _)
  rw [integral_mul_const,mass_one,one_mul]

omit [CompleteSpace Y] in
theorem mix_compact (hf : HasCompactSupport f) (μ : Measure X) [μ.IsAddHaarMeasure] (n : ℕ) :
    HasCompactSupport (mix μ n f) :=
  (compact μ n).convolution (lsmul ℝ ℝ) hf

theorem continuous_limit (hf : Continuous f) (hc : HasCompactSupport f)
    (μ : Measure X) [μ.IsAddHaarMeasure] :
    Tendsto (fun n => size μ (f-mix μ n f)) atTop (𝓝 0) := by
  let K := closedBall (0:X) 1 + tsupport f
  have hk : IsCompact K := (isCompact_closedBall _ _).add hc
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuous hf
  have hs (n : ℕ) : Function.support (mix μ n f) ⊆ K := by
    apply (support_convolution_subset (lsmul ℝ ℝ)).trans
    exact Set.add_subset_add (subset_closure.trans ((supported μ n).trans
      (closedBall_subset_closedBall (upper n)))) subset_closure
  have hz : ∫ _ : X, (0:ℝ) ∂μ = 0 := integral_zero _ _
  unfold size
  rw [← hz]
  apply tendsto_integral_of_dominated_convergence (K.indicator (fun _ => (M+M)^2))
  · intro n
    exact ((hf.sub (mix_smooth (μ:=μ) hf.locallyIntegrable n).continuous).norm.pow 2).aestronglyMeasurable
  · exact (integrable_indicator_iff hk.measurableSet).mpr
      (continuousOn_const.integrableOn_compact hk)
  · intro n
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _),Pi.sub_apply]
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        (add_le_add (hM _) (uniform_bound μ M hM _ _))) _
    have h₁ : f x = 0 := by
      by_contra hn
      exact hx ⟨0,mem_closedBall_self zero_le_one,x,subset_closure hn,zero_add _⟩
    have h₂ : mix μ n f x = 0 := by_contradiction fun hn => hx (hs n hn)
    simp [indicator_of_notMem hx,h₁,h₂]
  filter_upwards with x
  simpa using ((tendsto_const_nhds (x:=f x) |>.sub (pointwise hf μ x)).norm.pow 2)

end Blur
end Paper
end
