module

public import Paper.Foundation

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {K L D : Set X} {μ : Measure X} [μ.IsAddHaarMeasure]

local notation "d" => Module.finrank ℝ X

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Set E}

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem image_window (e : E ≃L[ℝ] X) (hc : IsCompact A) (hv : Convex ℝ A)
    (hi : (0:E) ∈ interior A) : Window (e '' A) := by
  have hz : (0:X) ∈ interior (e '' A) :=
    (e.toHomeomorph.image_interior A) ▸ (show (0:X) ∈ e.toHomeomorph '' interior A from
      ⟨_,hi,map_zero e⟩)
  exact ⟨⟨hc.image e.continuous,hv.linear_image e.toLinearEquiv.toLinearMap,0,hz⟩,hz⟩

theorem change_vars (μ : Measure X) [μ.IsAddHaarMeasure] (e : X ≃L[ℝ] X)
    (D : Set X) (f : X → ℝ) :
    (∫ x in e '' D, f x ∂μ) = |LinearMap.det (e : X →ₗ[ℝ] X)| * ∫ x in D, f (e x) ∂μ := by
  let c := |LinearMap.det (e : X →ₗ[ℝ] X)|
  have he : μ.map e.symm = ENNReal.ofReal c • μ := by
    ext S hS
    rw [Measure.map_apply e.symm.continuous.measurable hS,
      μ.addHaar_preimage_continuousLinearEquiv,Measure.smul_apply]
    rfl
  have hp : MeasurePreserving e (ENNReal.ofReal c • μ) μ := by
    refine ⟨e.continuous.measurable,?_⟩
    rw [← he,Measure.map_map e.continuous.measurable e.symm.continuous.measurable]
    simp
  rw [hp.setIntegral_image_emb e.toHomeomorph.toMeasurableEquiv.measurableEmbedding,
    Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_ofReal (show 0 ≤ c from abs_nonneg _)]
  rfl

end Paper
end
