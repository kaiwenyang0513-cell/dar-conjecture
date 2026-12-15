module

public import Paper.SmoothBounds
public import Paper.MinorBounds
public import Paper.StokesMinor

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

/-! ## Almost everywhere convergence of the mollified minors -/

variable (F : Fin n → X → ℝ) (V : Fin n → X) {L : Fin n → ℝ≥0}

def approx (μ : Measure X) (k : ℕ) (F : Fin n → X → ℝ) : Fin n → X → ℝ :=
  fun i => smooth μ k (F i)

omit [HasContDiffBump X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem minor_limit {A : ℕ → Fin n → X → ℝ} {x : X}
    (h : ∀ i j, Tendsto (fun k => dir (A k i) (V j) x) atTop (𝓝 (dir (F i) (V j) x))) :
    Tendsto (fun k => minor (A k) V x) atTop (𝓝 (minor F V x)) := by
  have ht : Tendsto (fun k => jac (A k) V x) atTop (𝓝 (jac F V x)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (h i)
  exact (continuous_id'.matrix_det.tendsto _).comp ht

theorem approx_minor (h : ∀ i, LipschitzWith (L i) (F i)) :
    ∀ᵐ x ∂μ, Tendsto (fun k => minor (approx μ k F) V x) atTop (𝓝 (minor F V x)) := by
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
    smooth_ae (μ:=μ) (h i) (V j)] with x hx
  exact minor_limit F V hx

theorem approx_test (h : ∀ i, LipschitzWith (L i) (F i)) (hψ : Integrable ψ μ) :
    Tendsto (fun k => ∫ x, ψ x * minor (approx μ k F) V x ∂μ) atTop
      (𝓝 (∫ x, ψ x * minor F V x ∂μ)) := by
  obtain ⟨M,_,hM⟩ := estimate L V
  apply tendsto_integral_of_dominated_convergence (fun x => ‖ψ x‖*M)
  · exact fun k => (test_integrable (F:=approx μ k F) (fun i => smooth_lip (h i) k) V hψ).1
  · exact hψ.norm.mul_const _
  · intro k
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM _ (fun i => smooth_lip (h i) k) x) (norm_nonneg _)
  filter_upwards [approx_minor F V h] with x hx using hx.const_mul _

theorem approx_replace {F : Fin (n+1) → X → ℝ} {L : Fin (n+1) → ℝ≥0}
    (V : Fin (n+1) → X) (h : ∀ i, LipschitzWith (L i) (F i)) (ψ : X → ℝ) :
    ∀ᵐ x ∂μ, Tendsto (fun k => minor (replaceFirst (approx μ k F) ψ) V x)
      atTop (𝓝 (minor (replaceFirst F ψ) V x)) := by
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
    smooth_ae (μ:=μ) (h i) (V j)] with x hx
  apply minor_limit
  intro i j
  cases i using Fin.cases with
  | zero => exact tendsto_const_nhds
  | succ i =>
    simp only [replaceFirst,Fin.cons_succ]
    exact hx _ _

end Minors
end Paper
end
