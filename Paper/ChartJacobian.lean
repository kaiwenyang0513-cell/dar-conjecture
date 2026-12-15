module

public import Paper.ChartVolume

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

/-! ## Substitution from time and radial coordinates into Euclidean space -/

variable (R : NormalChart X Y I)

def columns (V : Option I → Y) :=
  Matrix.of (fun i j => ⟪R.b i,V j⟫)

def jac (L : (ℝ × X) →L[ℝ] Y) := |(R.columns (fun i => L (R.axes i))).det|

omit [FiniteDimensional ℝ Y] in
theorem jac_eq (L : (ℝ × X) →L[ℝ] Y) :
    R.jac L = |(R.toAmbient.symm.toContinuousLinearMap.comp L).det| := by
  have he : LinearMap.toMatrix R.axes R.axes (R.toAmbient.symm.toContinuousLinearMap.comp L
      ).toLinearMap = R.columns (fun i => L (R.axes i)) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    exact R.from_repr _ _
  rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix R.axes,he,jac]

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem jac_continuous : Continuous R.jac :=
  (continuous_matrix fun _ _ => continuous_const.inner
    (continuous_id.clm_apply continuous_const)).matrix_det.abs

omit [FiniteDimensional ℝ Y] in
theorem jac_pos {L : (ℝ × X) →L[ℝ] Y} (h : Function.Injective L) :
    0 < R.jac L := by
  rw [R.jac_eq,abs_pos,ContinuousLinearMap.det]
  intro hz
  exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hz)
    (LinearMap.ker_eq_bot.mpr (R.toAmbient.symm.injective.comp h))

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {S : Set (ℝ × X)} {V : ℝ × X → Y} {D : ℝ × X → (ℝ × X) →L[ℝ] Y}

omit [FiniteDimensional ℝ Y] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y]
    [BorelSpace Y] in
theorem inverse_image (V : ℝ × X → Y) (S : Set (ℝ × X)) :
    R.toAmbient ⁻¹' (V '' S) = (R.toAmbient.symm ∘ V) '' S := by
  ext z
  constructor
  · rintro ⟨w,hw,h⟩
    exact ⟨w,hw,by rw [Function.comp_apply,h,ContinuousLinearEquiv.symm_apply_apply]⟩
  rintro ⟨w,hw,rfl⟩
  exact ⟨w,hw,(R.toAmbient.apply_symm_apply _).symm⟩

theorem substitute (hm : MeasurableSet S) (hi : InjOn V S)
    (hd : ∀ z ∈ S, HasFDerivAt V (D z) z) (g : Y → ℝ≥0∞) :
    (∫⁻ y in V '' S, g y) = ∫⁻ z in S, ENNReal.ofReal (R.jac (D z)) * g (V z) := by
  let f := R.toAmbient.symm ∘ V
  let A (z : ℝ × X) := R.toAmbient.symm.toContinuousLinearMap.comp (D z)
  have h₁ : MeasurableEmbedding R.toAmbient :=
    R.toAmbient.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have h₂ (z) (hz : z ∈ S) : HasFDerivWithinAt f (A z) S z :=
    (R.toAmbient.symm.hasFDerivAt.comp z (hd z hz)).hasFDerivWithinAt
  have h₃ : InjOn f S := R.toAmbient.symm.injective.comp_injOn hi
  rw [← R.preserving.map_eq,h₁.restrict_map,h₁.lintegral_map,R.inverse_image,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume.prod volume) hm h₂ h₃]
  simp only [A,f,Function.comp_apply,R.jac_eq,ContinuousLinearEquiv.apply_symm_apply]
  rfl

end NormalChart
end Paper
end
