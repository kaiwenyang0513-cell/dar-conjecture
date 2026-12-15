module

public import Paper.WeakVariableTest

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

open ConvexVol.Radial Metric SupportSets CutFamily
open scoped ContDiff
open Sections Sections.SmoothBody Matrix Module
open scoped Matrix.Norms.Operator MatrixOrder
namespace NormalChart
variable {X Y I : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [LinearOrder I] [Fintype I]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] {K L D : Set Y} {i j : I} {x v : X}
    {s t r : ℝ} {z : ℝ × X} {u w : Y}
variable {N : NormalChart X Y I}

open WithLp
variable {R : NormalChart X Y I} {a b c : ℝ} {p : ℕ} {A U : Set X} {y : Y}

variable (R : NormalChart X Y I)

variable [Nontrivial Y]

open Equality Compound Sweep
variable {T M : ℝ}

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {f : Y → ℝ≥0∞}

/-! ## Signed integration of the tests in the radial chart -/

omit [Nontrivial Y] in
theorem change_real {S : Set (ℝ × X)} {V : ℝ × X → Y} {D : ℝ × X → (ℝ × X) →L[ℝ] Y}
    (hm : MeasurableSet S) (hi : InjOn V S)
    (hd : ∀ z ∈ S, HasFDerivAt V (D z) z) (g : Y → ℝ) :
    (IntegrableOn g (V '' S) ↔ IntegrableOn (fun z => R.jac (D z) * g (V z)) S) ∧
    (∫ y in V '' S, g y) = ∫ z in S, R.jac (D z) * g (V z) := by
  let f := R.toAmbient.symm ∘ V
  let A (z : ℝ × X) := R.toAmbient.symm.toContinuousLinearMap.comp (D z)
  have h₁ : MeasurableEmbedding R.toAmbient :=
    R.toAmbient.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have h₂ (z) (hz : z ∈ S) : HasFDerivWithinAt f (A z) S z :=
    (R.toAmbient.symm.hasFDerivAt.comp z (hd z hz)).hasFDerivWithinAt
  have h₃ : InjOn f S := R.toAmbient.symm.injective.comp_injOn hi
  constructor
  · rw [← R.preserving.map_eq,h₁.integrableOn_map_iff,R.inverse_image,
      integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (volume.prod volume) hm h₂ h₃]
    simp only [A,f,Function.comp_apply,R.jac_eq,ContinuousLinearEquiv.apply_symm_apply,smul_eq_mul]
    rfl
  rw [← R.preserving.map_eq,h₁.restrict_map,h₁.integral_map,R.inverse_image,
    integral_image_eq_integral_abs_det_fderiv_smul (volume.prod volume) hm h₂ h₃]
  simp only [A,f,Function.comp_apply,R.jac_eq,ContinuousLinearEquiv.apply_symm_apply,smul_eq_mul]
  rfl

end NormalChart
end Paper
end
