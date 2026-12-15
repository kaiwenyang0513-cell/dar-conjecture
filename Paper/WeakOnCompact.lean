module

public import Paper.LocalExtensions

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

/-! ## Compact subsets of the common domain -/

variable {K T : Set X}

omit [HasContDiffBump X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem agree {G : Fin n → X → ℝ} (h : ∀ i, EqOn (F i) (G i) K) (hx : x ∈ interior K) :
    minor F V x = minor G V x := by
  have he (i : Fin n) : F i =ᶠ[𝓝 x] G i := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy using h i hy
  unfold minor
  congr 1
  ext i j
  rw [jac,jac,Matrix.of_apply,Matrix.of_apply,dir,dir,(he i).fderiv_eq]

omit [HasContDiffBump X] [FiniteDimensional ℝ X] [BorelSpace X] [μ.IsAddHaarMeasure] in
theorem set_test {G : Fin n → X → ℝ} (h : ∀ i, EqOn (F i) (G i) K)
    (hT : T ⊆ interior K) (hm : MeasurableSet T) (ψ : X → ℝ) :
    (∫ x in T, ψ x * minor F V x ∂μ) = ∫ x, T.indicator ψ x * minor G V x ∂μ := by
  rw [← integral_indicator hm]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ T
  · rw [indicator_of_mem hx,indicator_of_mem hx,agree V h (hT hx)]
  rw [indicator_of_notMem hx,indicator_of_notMem hx,zero_mul]

theorem weak_compact (hK : IsCompact K) (hT : T ⊆ interior K) (hm : MeasurableSet T)
    (hA : ∀ᶠ k in atTop, ∀ i, LipschitzOnWith (L i) (A k i) K)
    (hF : ∀ i, LipschitzOnWith (L i) (F i) K)
    (ht : ∀ i, TendstoUniformlyOn (fun k => A k i) (F i) atTop K)
    (hψ : IntegrableOn ψ T μ) :
    Tendsto (fun k => ∫ x in T, ψ x * minor (A k) V x ∂μ)
      atTop (𝓝 (∫ x in T, ψ x * minor F V x ∂μ)) := by
  choose g w hg hG hw hW hu using fun i =>
    uniform_extend hK (hF i) (hA.mono fun _ hk => hk i) (ht i)
  have hl := weak V (A:=fun k i => w i k) (fun k i => hw i k) hg hu _
    ((integrable_indicator_iff hm).mpr hψ)
  rw [set_test V hG hT hm]
  apply hl.congr'
  filter_upwards [eventually_all.mpr hW] with k hk
  exact (set_test (μ:=μ) V hk hT hm ψ).symm

end Minors
end Paper
end
