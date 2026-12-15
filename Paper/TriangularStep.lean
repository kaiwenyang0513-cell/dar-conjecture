module

public import Paper.LastSubstitution

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Triangle
open Cells
open Real Scalar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S F G : Set (E × ℝ)} {f g h : E × ℝ → ℝ} {x y : E} {u v t r a b c : ℝ} {k : ℕ}

variable (Y : Plan (base S) (base F) (marginal S f) (marginal F g) k)
    (Z : Plan (base S) (base G) (marginal S f) (marginal G h) k)
    (hs : Patch S f) (hf : Patch F g) (hg : Patch G h)

/-! ## Tonelli and the inductive substitution formula -/

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
include hs in
theorem vertical_integral {H : E × ℝ → ℝ≥0∞}
    (hH : AEMeasurable H ((μ.prod volume).restrict S)) :
    ∫⁻ p in S, H p ∂μ.prod volume =
      ∫⁻ x in base S, ∫⁻ t in vertical S x, H (x,t) ∂volume ∂μ := by
  rw [← lintegral_indicator hs.open_set.measurableSet,lintegral_prod _
    ((aemeasurable_indicator_iff hs.open_set.measurableSet).mpr hH),
    ← lintegral_indicator (base_open hs).measurableSet]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ base S
  · rw [Set.indicator_of_mem hx,← lintegral_indicator (vertical_open hs x).measurableSet]
    rfl
  · have hn (t : ℝ) : (x,t) ∉ S := fun h => hx (first_mem h)
    rw [Set.indicator_of_notMem hx]
    simp only [Set.indicator_of_notMem (hn _),lintegral_zero]

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem join_substitution (hbase : Substitute Y Z μ) :
    Substitute (join Y hs hf) (join Z hs hg) (μ.prod volume) := by
  intro a b c ha hb hc hp H hH
  let W := join Y hs hf
  let V := join Z hs hg
  have h₁ := ((jac_cont W V a b c).aemeasurable (μ:=μ.prod volume)
    hs.open_set.measurableSet).ennreal_ofReal
  have h₂ := hH.comp_aemeasurable ((mix_cont W V a b c).aemeasurable
    (μ:=μ.prod volume) hs.open_set.measurableSet)
  have h₃ : AEMeasurable (fun x => ENNReal.ofReal (jac W V a b c x) * H (mix W V a b c x))
      ((μ.prod volume).restrict S) := h₁.mul h₂
  rw [vertical_integral hs h₃,lintegral_prod H hH.aemeasurable]
  refine le_trans ?_ (hbase a b c ha hb hc hp _ hH.lintegral_prod_right')
  apply setLIntegral_mono' (base_open hs).measurableSet
  intro x hx
  dsimp only [W,V]
  simp_rw [jac_join Y Z hs hf hg,mix_join Y Z hs hf hg,
    ENNReal.ofReal_mul (jac_nonneg Y Z ha hb hc hx),mul_assoc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (last_change Y Z hs hf hg ha hb hc hp x
    (fun t => H (mix Y Z a b c x,t))) _

theorem product_step (hbase : Couplings μ k) : Couplings (μ.prod (volume : Measure ℝ)) (k+1) := by
  intro S F G f g h hs hf hg h₁ h₂
  obtain ⟨Y,Z,hsub⟩ := hbase (marginal_patch hs) (marginal_patch hf) (marginal_patch hg)
    (by rw [total_marginal hs,total_marginal hf,h₁])
    (by rw [total_marginal hs,total_marginal hg,h₂])
  exact ⟨join Y hs hf,join Z hs hg,join_substitution Y Z hs hf hg hsub⟩

end Triangle
end Paper
end
