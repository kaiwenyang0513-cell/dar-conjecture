module

public import Paper.Change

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

/-! ## The fixed Jacobian for a real linear change of coordinates

Both the half-space test and the oblique product formula compare Haar
measures on different spaces. We use the scalar of the image measure. -/

namespace Coordinates

variable {Y Z : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Z] [BorelSpace Z]

def factor (μ : Measure Y) [μ.IsAddHaarMeasure] (ν : Measure Z) [ν.IsAddHaarMeasure]
    (e : Y ≃L[ℝ] Z) : ℝ≥0∞ := (μ.map e).addHaarScalarFactor ν

theorem positive (μ : Measure Y) [μ.IsAddHaarMeasure] (ν : Measure Z) [ν.IsAddHaarMeasure]
    (e : Y ≃L[ℝ] Z) : 0 < (factor μ ν e).toReal :=
  ENNReal.toReal_pos (ENNReal.coe_pos.mpr
    (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure (μ.map e) ν)).ne' ENNReal.coe_ne_top

variable [FiniteDimensional ℝ Z]

theorem preserving (μ : Measure Y) [μ.IsAddHaarMeasure] (ν : Measure Z) [ν.IsAddHaarMeasure]
    (e : Y ≃L[ℝ] Z) : MeasurePreserving e μ (factor μ ν e • ν) := by
  refine ⟨e.continuous.measurable,?_⟩
  rw [factor,← ENNReal.smul_def]
  exact Measure.isAddLeftInvariant_eq_smul _ _

theorem integral_image (μ : Measure Y) [μ.IsAddHaarMeasure] (ν : Measure Z) [ν.IsAddHaarMeasure]
    (e : Y ≃L[ℝ] Z) (A : Set Y) (f : Z → ℝ) :
    (∫ y in A, f (e y) ∂μ) = (factor μ ν e).toReal * ∫ z in e '' A, f z ∂ν := by
  have h := (preserving μ ν e).setIntegral_image_emb
    e.toHomeomorph.toMeasurableEquiv.measurableEmbedding f A
  rw [Measure.restrict_smul,integral_smul_measure,smul_eq_mul] at h
  exact h.symm

end Coordinates

end Paper
end
