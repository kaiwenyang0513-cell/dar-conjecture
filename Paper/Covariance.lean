module

public import Paper.Minimum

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
def adjointSlope (e : X ≃L[ℝ] X) (a : X) :=
  (InnerProductSpace.toDual ℝ X).symm ((innerSL ℝ a).comp e.toContinuousLinearMap)

omit [MeasurableSpace X] [BorelSpace X] in
theorem adjointSlope_inner (e : X ≃L[ℝ] X) (a x : X) :
    ⟪adjointSlope e a,x⟫ = ⟪a,e x⟫ := by
  unfold adjointSlope
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

theorem mass_image (μ : Measure X) [μ.IsAddHaarMeasure] (e : X ≃L[ℝ] X)
    (D : Set X) (a : X) :
    Tilt.mass μ (e '' D) a =
      |LinearMap.det (e : X →ₗ[ℝ] X)| * Tilt.mass μ D (adjointSlope e a) := by
  simp only [Tilt.mass,change_vars μ e,adjointSlope_inner]

theorem covariance (μ : Measure X) [μ.IsAddHaarMeasure] (e : X ≃L[ℝ] X) (hd : Window D) :
    psi μ (e '' D) = |LinearMap.det (e : X →ₗ[ℝ] X)| * psi μ D := by
  apply le_antisymm
  · let a := tilt μ D
    have he : adjointSlope e (adjointSlope e.symm a) = a := by
      apply ext_inner_right ℝ
      intro x
      rw [adjointSlope_inner,adjointSlope_inner,e.symm_apply_apply]
    apply (le_tilt μ _ (adjointSlope e.symm a)).trans_eq
    change Tilt.mass μ (e '' D) (adjointSlope e.symm a) = _
    rw [mass_image,he,(show Tilt.mass μ D a = _ from (best_tilt μ hd).best)]
  apply le_ciInf
  intro a
  change _ ≤ Tilt.mass μ (e '' D) a
  rw [mass_image]
  exact mul_le_mul_of_nonneg_left (le_tilt _ _ _) (abs_nonneg _)

theorem image_tilt (μ : Measure X) [μ.IsAddHaarMeasure] (e : X ≃L[ℝ] X) (hd : Window D) :
    adjointSlope e (tilt μ (e '' D)) = tilt μ D := by
  have hi := image_window e hd.compact hd.convex hd.zero
  have he := (best_tilt μ hi).best
  rw [mass_image,covariance μ e hd] at he
  have hp := psi_pos μ hi
  rw [covariance μ e hd] at hp
  exact Best.unique ⟨hd,mul_left_cancel₀ (left_ne_zero_of_mul hp.ne') he⟩ (best_tilt μ hd)

end Paper
end
