module

public import Paper.SmoothApproximation

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped Pointwise RealInnerProductSpace ContDiff NNReal
noncomputable section
namespace Paper
namespace Minors

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    {n m : ℕ} {f g ψ : X → ℝ} {x v w : X} {C : ℝ≥0}

/-! ## Bounds and measurability for differential minors -/

variable {F : Fin n → X → ℝ} {L : Fin n → ℝ≥0}

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem estimate (L : Fin n → ℝ≥0) (V : Fin n → X) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ F : Fin n → X → ℝ, (∀ i, LipschitzWith (L i) (F i)) →
      ∀ x, ‖minor F V x‖ ≤ M := by
  let K := (univ : Set (Fin n)).pi fun i => (univ : Set (Fin n)).pi fun j =>
    closedBall (0:ℝ) (L i * ‖V j‖)
  have hk : IsCompact K := isCompact_univ_pi fun _ =>
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hc : Continuous fun A : Fin n → Fin n → ℝ => (Matrix.of A).det :=
    (continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)).matrix_det
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M 0,le_max_right _ _,fun F hf x => le_trans ?_ (le_max_left _ _)⟩
  apply hM (fun i j => dir (F i) (V j) x)
  intro i _ j _
  rw [mem_closedBall,dist_zero_right]
  exact dir_bound (hf i) _ _

omit [FiniteDimensional ℝ X] in
theorem measurable_minor (F : Fin n → X → ℝ) (V : Fin n → X) : Measurable (minor F V) := by
  have hc : Continuous fun A : Fin n → Fin n → ℝ => (Matrix.of A).det :=
    (continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)).matrix_det
  exact hc.measurable.comp (Measurable.of_eval fun i => Measurable.of_eval fun j =>
    dir_measurable (F i) (V j))

omit [FiniteDimensional ℝ X] [μ.IsAddHaarMeasure] in
theorem test_integrable (h : ∀ i, LipschitzWith (L i) (F i)) (V : Fin n → X)
    (hψ : Integrable ψ μ) : Integrable (fun x => ψ x * minor F V x) μ := by
  obtain ⟨M,_,hM⟩ := estimate L V
  exact (hψ.norm.mul_const M).mono'
    (hψ.aestronglyMeasurable.mul (measurable_minor _ _).aestronglyMeasurable)
    (Eventually.of_forall fun x => by
      rw [norm_mul];exact mul_le_mul_of_nonneg_left (hM F h x) (norm_nonneg _))

end Minors
end Paper
end
