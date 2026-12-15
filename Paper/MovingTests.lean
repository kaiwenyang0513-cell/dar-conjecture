module

public import Paper.WeakTests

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

variable {A : ℕ → Fin n → X → ℝ} {F : Fin n → X → ℝ} {L : Fin n → ℝ≥0}
    (V : Fin n → X)

/-! ## Allowing one uniformly convergent factor in the test function -/

omit [HasContDiffBump X] [FiniteDimensional ℝ X] in
theorem weak_vary (h : Weak μ A F V) (hA : ∀ k i, LipschitzWith (L i) (A k i))
    {g : ℕ → X → ℝ} (hg : ∀ k, Continuous (g k)) (hf : Continuous f)
    (ht : TendstoUniformly g f atTop) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    Tendsto (fun k => ∫ x, (g k x * ψ x) * minor (A k) V x ∂μ)
      atTop (𝓝 (∫ x, (f x * ψ x) * minor F V x ∂μ)) := by
  obtain ⟨M,hm,hM⟩ := estimate L V
  have h₁ := hψ.integrable_of_hasCompactSupport (μ:=μ) hc
  have h₂ : Integrable (fun x => f x * ψ x) μ :=
    (hf.mul hψ).integrable_of_hasCompactSupport hc.mul_left
  have h₃ (k) : Integrable (fun x => g k x * ψ x) μ :=
    ((hg k).mul hψ).integrable_of_hasCompactSupport hc.mul_left
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hd,hδ⟩ := exists_pos_mul_lt (half_pos he) (M*(∫ x, ‖ψ x‖ ∂μ))
  filter_upwards [Metric.tendstoUniformly_iff.mp ht δ hd,
    Metric.tendsto_nhds.mp (h _ h₂) (ε/2) (half_pos he)] with k hk he'
  have hb : (∫ x, ‖g k x * ψ x - f x * ψ x‖ ∂μ) ≤ δ * (∫ x, ‖ψ x‖ ∂μ) := by
    rw [← integral_const_mul]
    apply integral_mono ((h₃ k).sub h₂).norm (h₁.norm.const_mul _)
    intro x
    have hx := hk x
    rw [dist_comm,dist_eq_norm] at hx
    change ‖g k x * ψ x - f x * ψ x‖ ≤ _
    rw [← sub_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right hx.le (norm_nonneg _)
  have hu := (integral_distance V (hA k) (h₃ k) h₂ (hM _ (hA k))).trans
    (mul_le_mul_of_nonneg_left hb hm)
  rw [mul_left_comm M δ,mul_comm δ] at hu
  exact lt_of_le_of_lt (dist_triangle _ _ _)
    ((add_lt_add (hu.trans_lt hδ) he').trans_eq (add_halves ε))

end Minors
end Paper
end
