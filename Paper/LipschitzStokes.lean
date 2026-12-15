module

public import Paper.MinorApproximation

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped Pointwise RealInnerProductSpace ContDiff NNReal
noncomputable section
namespace Paper
namespace Minors

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    {n m : ℕ} {f g ψ : X → ℝ} {x v w : X} {C : ℝ≥0}

open ContinuousLinearMap
open scoped Convolution

variable [HasContDiffBump X]

variable {F : Fin (n+1) → X → ℝ} {L : Fin (n+1) → ℝ≥0} (V : Fin (n+1) → X)

/-! ## Stokes for Lipschitz rows by smoothing and dominated convergence -/

theorem approx_tail_test (h : ∀ i, LipschitzWith (L i) (F i))
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    Tendsto (fun k => ∫ x, approx μ k F 0 x * minor (replaceFirst (approx μ k F) ψ) V x ∂μ)
      atTop (𝓝 (∫ x, F 0 x * minor (replaceFirst F ψ) V x ∂μ)) := by
  obtain ⟨R,hr⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hψ (by simp)
  let D : Fin (n+1) → ℝ≥0 := Fin.cons R (fun i => L i.succ)
  have hl (k : ℕ) (i : Fin (n+1)) :
      LipschitzWith (D i) (replaceFirst (approx μ k F) ψ i) := by
    cases i using Fin.cases with
    | zero => exact hr
    | succ i =>
      simp only [D,replaceFirst,Fin.cons_succ]
      exact smooth_lip (h i.succ) k
  obtain ⟨M,hm,hM⟩ := estimate D V
  let G := fun x => (‖F 0 x‖ + L 0)*M
  have hg : Continuous G := ((h 0).continuous.norm.add continuous_const).mul continuous_const
  apply tendsto_integral_of_dominated_convergence ((tsupport ψ).indicator G)
  · intro k
    exact ((smooth_all (μ:=μ) (h 0).continuous k).continuous.stronglyMeasurable.mul
      (measurable_minor (replaceFirst (approx μ k F) ψ) V).stronglyMeasurable).aestronglyMeasurable
  · exact (integrable_indicator_iff (isClosed_tsupport ψ).measurableSet).mpr
      (hg.continuousOn.integrableOn_compact hc)
  · intro k
    filter_upwards with x
    by_cases hx : x ∈ tsupport ψ
    · rw [indicator_of_mem hx,norm_mul]
      exact mul_le_mul (smooth_bound (h 0) x k) (hM _ (hl k) x) (norm_nonneg _)
        (by positivity)
    rw [indicator_of_notMem hx,vanish _ _ hx,mul_zero,norm_zero]
  filter_upwards [approx_replace (μ:=μ) V h ψ] with x hx
  exact (smooth_limit (h 0).continuous x).mul hx

theorem stokes (h : ∀ i, LipschitzWith (L i) (F i))
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    (∫ x, ψ x * minor F V x ∂μ) = - ∫ x, F 0 x * minor (replaceFirst F ψ) V x ∂μ := by
  refine tendsto_nhds_unique_of_eventuallyEq
    (approx_test F V h (hψ.continuous.integrable_of_hasCompactSupport (μ:=μ) hc))
    (approx_tail_test V h hψ hc).neg ?_
  exact Eventually.of_forall fun k =>
    smooth_stokes _ V (fun i => smooth_all (h i).continuous k) hψ hc

end Minors
end Paper
end
