module

public import Paper.LipschitzStokes
public import Paper.SmoothTests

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

/-! ## From smooth tests to weak star convergence against all L¹ functions -/

omit [FiniteDimensional ℝ X] [HasContDiffBump X] [μ.IsAddHaarMeasure] in
theorem integral_distance (h : ∀ i, LipschitzWith (L i) (F i)) (hf : Integrable f μ)
    (hg : Integrable g μ) {M : ℝ} (hb : ∀ x, ‖minor F V x‖ ≤ M) :
    dist (∫ x, f x * minor F V x ∂μ) (∫ x, g x * minor F V x ∂μ) ≤
      M * ∫ x, ‖f x - g x‖ ∂μ := by
  rw [dist_eq_norm,← integral_sub (test_integrable h V hf) (test_integrable h V hg),
    ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((hf.sub hg).norm.const_mul M)
  filter_upwards with x
  rw [← sub_mul,norm_mul,mul_comm M]
  exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)

def Weak (μ : Measure X) (A : ℕ → Fin n → X → ℝ)
    (F : Fin n → X → ℝ) (V : Fin n → X) :=
  ∀ ψ : X → ℝ, Integrable ψ μ → Tendsto (fun k => ∫ x, ψ x * minor (A k) V x ∂μ)
    atTop (𝓝 (∫ x, ψ x * minor F V x ∂μ))

theorem weak_of_smooth (hA : ∀ k i, LipschitzWith (L i) (A k i))
    (hF : ∀ i, LipschitzWith (L i) (F i))
    (h : ∀ ψ : X → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      Tendsto (fun k => ∫ x, ψ x * minor (A k) V x ∂μ) atTop
        (𝓝 (∫ x, ψ x * minor F V x ∂μ))) : Weak μ A F V := by
  intro f hf
  obtain ⟨M,hm,hM⟩ := estimate L V
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨δ,hd,hδ⟩ := exists_pos_mul_lt (show 0 < ε/3 by positivity) M
  obtain ⟨g,hg,hc,hl⟩ := smooth_test hf hd
  have hi := hg.continuous.integrable_of_hasCompactSupport (μ:=μ) hc
  have hb (D : Fin n → X → ℝ) (hD : ∀ i, LipschitzWith (L i) (D i)) :
      dist (∫ x, f x * minor D V x ∂μ) (∫ x, g x * minor D V x ∂μ) < ε/3 :=
    (integral_distance V hD hf hi (hM D hD)).trans_lt
      ((mul_le_mul_of_nonneg_left hl hm).trans_lt hδ)
  filter_upwards [Metric.tendsto_nhds.mp (h g hg hc) (ε/3) (by positivity)] with k hk
  refine lt_of_le_of_lt (dist_triangle _ (∫ x, g x * minor (A k) V x ∂μ) _) ?_
  have hm' := dist_triangle (∫ x, g x * minor (A k) V x ∂μ)
    (∫ x, g x * minor F V x ∂μ) (∫ x, f x * minor F V x ∂μ)
  rw [dist_comm (∫ x, g x * minor F V x ∂μ)] at hm'
  linarith only [hk,hm',hb _ (hA k),hb F hF]

end Minors
end Paper
end
