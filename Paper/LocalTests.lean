module

public import Paper.WeakOnCompact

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

/-! ## Varying the test on a relatively compact integration set -/

variable {K T : Set X} {u : ℕ → X → ℝ}

theorem weak_vary_compact (hK : IsCompact K) (hT : T ⊆ interior K) (hm : MeasurableSet T)
    (hA : ∀ᶠ k in atTop, ∀ i, LipschitzOnWith (L i) (A k i) K)
    (hF : ∀ i, LipschitzOnWith (L i) (F i) K)
    (ht : ∀ i, TendstoUniformlyOn (fun k => A k i) (F i) atTop K)
    (hψ : ContinuousOn ψ K) (hu : ∀ᶠ k in atTop, ContinuousOn (u k) K)
    (hc : TendstoUniformlyOn u ψ atTop T) :
    Tendsto (fun k => ∫ x in T, u k x * minor (A k) V x ∂μ)
      atTop (𝓝 (∫ x in T, ψ x * minor F V x ∂μ)) := by
  have hsub := hT.trans interior_subset
  have hfin := measure_mono (μ:=μ) hsub |>.trans_lt hK.measure_lt_top
  have hi {v : X → ℝ} (hv : ContinuousOn v K) : IntegrableOn v T μ :=
    (hv.integrableOn_compact hK).mono_set hsub
  have hl := weak_compact V hK hT hm hA hF ht (hi hψ)
  obtain ⟨M,h₀,hM⟩ := estimate L V
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hd,hδ⟩ := exists_pos_mul_lt (half_pos he) (M * μ.real T)
  filter_upwards [hA,hu,Metric.tendstoUniformlyOn_iff.mp hc δ hd,
    Metric.tendsto_nhds.mp hl (ε/2) (half_pos he)] with k hk hku hkc he'
  choose D hD hE using fun i => (hk i).extend_real
  have hb : (∫ x, ‖T.indicator (u k) x - T.indicator ψ x‖ ∂μ) ≤ δ * μ.real T := by
    change (∫ x, ‖(T.indicator (u k) - T.indicator ψ) x‖ ∂μ) ≤ _
    rw [← indicator_sub']
    simp_rw [norm_indicator_eq_indicator_norm]
    rw [integral_indicator hm]
    apply le_trans (le_abs_self _)
    rw [← Real.norm_eq_abs]
    apply norm_setIntegral_le_of_norm_le_const hfin
    intro x hx
    rw [norm_norm,Pi.sub_apply,← dist_eq_norm,dist_comm]
    exact (hkc x hx).le
  have ha := (integral_distance V hD ((integrable_indicator_iff hm).mpr (hi hku))
    ((integrable_indicator_iff hm).mpr (hi hψ)) (hM _ hD)).trans
      (mul_le_mul_of_nonneg_left hb h₀)
  rw [mul_left_comm M δ,mul_comm δ] at ha
  have hg (i) : EqOn (A k i) (D i) K := hE i
  rw [← set_test V hg hT hm,← set_test V hg hT hm] at ha
  exact lt_of_le_of_lt (dist_triangle _ _ _)
    ((add_lt_add (ha.trans_lt hδ) he').trans_eq (add_halves ε))

end Minors
end Paper
end
