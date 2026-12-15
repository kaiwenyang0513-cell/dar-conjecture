module

public import Paper.SlabMap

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

variable [Nontrivial Y] {A : Set ℝ} {U T : Set X}

open Equality
variable {a b c d q : ℝ} {F G : Y → ℝ} {y : Y}

/-! ## The normal-coordinate mass is the absolute space-time Jacobian -/

variable (N : NormalChart X Y I)

def axes : Basis (Option I) ℝ (ℝ × X) :=
  ((Basis.singleton Unit ℝ).prod N.e.toBasis).reindex
    (show Unit ⊕ I ≃ Option I from
      (Equiv.sumComm _ _).trans (Equiv.optionEquivSumPUnit I).symm)

def toAmbient : (ℝ × X) ≃L[ℝ] Y :=
  (N.axes.repr.trans N.b.toBasis.repr.symm).toContinuousLinearEquiv

def mass (K L : Set Y) (z : ℝ × X) := (N.chart K L).frame.mass z

omit [Nontrivial Y] [FiniteDimensional ℝ X] in
theorem axes_apply (K L : Set Y) (i : Option I) :
    N.axes i = (N.chart K L).dir i := by
  rw [axes,Basis.reindex_apply,Basis.prod_apply]
  cases i with
  | none =>
    change ((Basis.singleton Unit ℝ) (), (0:X)) = ((1:ℝ),0)
    rw [Basis.singleton_apply]
  | some i => rfl

omit [Nontrivial Y] [FiniteDimensional ℝ Y] in
theorem from_repr (y : Y) (i : Option I) :
    N.axes.repr (N.toAmbient.symm y) i = ⟪N.b i,y⟫ := by
  change N.axes.repr (N.axes.repr.symm (N.b.toBasis.repr y)) i = _
  rw [LinearEquiv.apply_symm_apply,N.b.coe_toBasis_repr_apply,N.b.repr_apply_apply]

omit [Nontrivial Y] in
theorem velocity_matrix (K L : Set Y) (z : ℝ × X) :
    LinearMap.toMatrix N.axes N.axes
      (N.toAmbient.symm.toContinuousLinearMap.comp (fderiv ℝ (N.position K L) z)).toLinearMap =
      (N.chart K L).D z := by
  ext i j
  rw [LinearMap.toMatrix_apply,N.axes_apply K L]
  exact N.from_repr _ _

omit [Nontrivial Y] in
theorem motion_det (K L : Set Y) (z : ℝ × X) :
    |(N.toAmbient.symm.toContinuousLinearMap.comp (fderiv ℝ (N.position K L) z)).det| =
    N.mass K L z := by
  rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix N.axes,N.velocity_matrix]
  rfl

omit [Nontrivial Y] in
theorem Pair.change (H : Pair K L) [MeasurableSpace X] [BorelSpace X]
    (μ : Measure (ℝ × X)) [μ.IsAddHaarMeasure] {S : Set (ℝ × X)} (hm : MeasurableSet S)
    (hi : InjOn (N.position K L) S) :
    μ.real (N.toAmbient ⁻¹' (N.position K L '' S)) = ∫ z in S, N.mass K L z ∂μ := by
  let f := N.toAmbient.symm ∘ N.position K L
  have he : N.toAmbient ⁻¹' (N.position K L '' S) = f '' S := by
    ext z
    constructor
    · rintro ⟨w,hw,h⟩
      exact ⟨w,hw,by rw [show f w = N.toAmbient.symm _ from rfl,h,
        ContinuousLinearEquiv.symm_apply_apply]⟩
    rintro ⟨w,hw,rfl⟩
    exact ⟨w,hw,(N.toAmbient.apply_symm_apply _).symm⟩
  have hd (z : ℝ × X) (_ : z ∈ S) :
      HasFDerivWithinAt f (N.toAmbient.symm.toContinuousLinearMap.comp
        (fderiv ℝ (N.position K L) z)) S z :=
    (N.toAmbient.symm.hasFDerivAt.comp z
      ((H.position_smooth N).differentiable (by simp) z).hasFDerivAt).hasFDerivWithinAt
  have hj : InjOn f S := N.toAmbient.symm.injective.comp_injOn hi
  have hu := integral_image_eq_integral_abs_det_fderiv_smul μ hm hd hj (fun _ => (1:ℝ))
  rw [he]
  simpa only [setIntegral_const,smul_eq_mul,mul_one,N.motion_det] using hu

end NormalChart
end Paper
end
