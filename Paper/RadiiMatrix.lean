module

public import Paper.InvertRadii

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

namespace Sections
open ConvexVol.Radial Metric SupportSets CutFamily
variable {P Q R : Set X} {s γ ε η a b α β r : ℝ} {N : ℕ} [NeZero N] {U : Rotation X N}
    {u x y z : X}

open WithLp Module
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {b₀ c₀ z₀ : Y} {v : X} {t : ℝ}

open Matrix Compound
open scoped MatrixOrder
variable {I : Type*} [LinearOrder I] [Fintype I] {p m : ℕ}
    {O : Set Y}

namespace Upper
variable (H : Upper X Y) (b : OrthonormalBasis I ℝ Y)
omit [MeasurableSpace X] [BorelSpace X]

/-! ## Positive definiteness and inversion of the matrix of principal radii -/

omit [MeasurableSpace Y] [BorelSpace Y]

def radiusMatrix (D : Set X) (w : Y) := Coef.mat b (H.radii D w)

omit [FiniteDimensional ℝ Y] in
theorem radii_continuous (hd : SmoothBody D) : Continuous (H.radiusMatrix b D) :=
  (Coef.continuous b).comp ((H.inverse_smooth hd).continuous_fderiv (by simp))

theorem matrices_inverse (hd : SmoothBody D) (w : Y) :
    Coef.mat b (H.hess D (H.inverseSlope D w)) * H.radiusMatrix b D w = 1 := by
  obtain ⟨T,he,hg⟩ := H.grad_deriv hd w
  have hh : (H.hess D (H.inverseSlope D w)).toLinearMap.comp (H.radii D w).toLinearMap =
      LinearMap.id := by
    rw [hess,hg.fderiv,← he]
    ext v
    exact T.symm_apply_apply v
  rw [radiusMatrix,Coef.mat,Coef.mat,← LinearMap.toMatrix_comp,hh,LinearMap.toMatrix_id]

theorem inverse_density (hd : SmoothBody D) (p : ℕ) (w : Y) :
    H.density b D p (H.inverseSlope D w) = lift p (H.radiusMatrix b D w)⁻¹ := by
  rw [density,Matrix.inv_eq_left_inv (H.matrices_inverse b hd w)]

theorem radii_positive (hd : SmoothBody D) (w : Y) : (H.radiusMatrix b D w).PosDef := by
  obtain ⟨_,_,hg⟩ := H.grad_deriv hd w
  have hb := (H.inverse_mem hd w).1
  have he := H.matrices_inverse b hd w
  have ha := Coef.positive b (H.symmetry hd.toRounded hb hg.differentiableAt)
    (H.psd hd.toRounded hb hg.differentiableAt)
  have him : IsUnit (H.radiusMatrix b D w) := by
    rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    have hm := congrArg det he
    rw [det_mul,det_one] at hm
    exact (mul_ne_zero_iff.mp (hm.trans_ne one_ne_zero)).2
  rw [← Matrix.inv_eq_left_inv he] at ha
  let := him.invertible
  have hh := ha.inv
  rw [Matrix.inv_inv_of_invertible] at hh
  exact hh.posDef_iff_isUnit.mpr him

theorem radii_det (hd : SmoothBody D) (w : Y) :
    |(H.radii D w).det| = (H.radiusMatrix b D w).det := by
  have he : (H.radiusMatrix b D w).det = (H.radii D w).det :=
    LinearMap.det_toMatrix b.toBasis _
  rw [← he,abs_of_pos (H.radii_positive b hd w).det_pos]

end Upper

end Sections
end Paper
end
