module

public import Paper.RadialCoordinates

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

/-! ## Positivity and continuity of the radial density -/

def radialFrame (x : X) : ℝ × X →L[ℝ] Y :=
  (ContinuousLinearMap.fst ℝ ℝ X).smulRight (R.u x) +
    (fderiv ℝ R.u x).comp (ContinuousLinearMap.snd ℝ ℝ X)

section
omit [FiniteDimensional ℝ Y]
omit [FiniteDimensional ℝ X] in
theorem radialFrame_apply (x : X) (z : ℝ × X) :
    R.radialFrame x z = z.1 • R.u x + fderiv ℝ R.u x z.2 := rfl

omit [FiniteDimensional ℝ X] in
theorem radial_injective (x : X) : Function.Injective (R.radialFrame x) := by
  have h (z : ℝ × X) : ⟪R.u x,R.radialFrame x z⟫ = z.1 := by
    rw [R.radialFrame_apply,inner_add_right,real_inner_smul_right,R.tangent,
      real_inner_self_eq_norm_sq,R.unit,one_pow,mul_one,add_zero]
  intro z w he
  have h₁ : z.1 = w.1 := (h z).symm.trans ((congrArg (⟪R.u x,·⟫) he).trans (h w))
  rw [radialFrame_apply,radialFrame_apply,h₁] at he
  exact Prod.ext h₁ (R.immersive _ (add_left_cancel he))

omit [FiniteDimensional ℝ X] in
theorem sphericalJac_eq (x : X) : R.sphericalJac x = R.jac (R.radialFrame x) := by
  rw [R.jac_columns]
  simp only [R.radialFrame_apply,one_smul,map_zero,add_zero,zero_smul,zero_add]
  rfl

theorem spherical_pos (x : X) : 0 < R.sphericalJac x :=
  (R.sphericalJac_eq x).symm ▸ R.jac_pos (R.radial_injective x)

omit [FiniteDimensional ℝ X] in
theorem spherical_continuous : Continuous R.sphericalJac := by
  rw [show R.sphericalJac = fun x => R.jac (R.radialFrame x) from funext R.sphericalJac_eq]
  exact R.jac_continuous.comp (((ContinuousLinearMap.smulRightL ℝ (ℝ × X) Y
    (ContinuousLinearMap.fst ℝ ℝ X)).continuous.comp R.smooth.continuous).add
    ((R.smooth.continuous_fderiv (by simp)).clm_comp continuous_const))

end

theorem cone_pos (hd : Window D) (x : X) : 0 < R.coneJac D x :=
  mul_pos (R.spherical_pos x) (pow_pos (R.radius_pos hd x) _)

omit [FiniteDimensional ℝ X] in
theorem cone_continuous (hd : Window D) : Continuous (R.coneJac D) :=
  R.spherical_continuous.mul ((((rate_continuous hd).comp R.smooth.continuous).inv₀
    (fun x => (rate_pos hd (R.ne_zero x)).ne')).pow _)

variable [Nontrivial Y]

theorem area_pos (hd : Window D) (x : X) : 0 < R.area D x :=
  div_pos (R.cone_pos hd x) (ht_pos hd (Gauge.normal_ne hd (R.ne_zero x)))

omit [FiniteDimensional ℝ X] in
theorem area_continuous (hd : Window D) (hp : Padded D a) : Continuous (R.area D) :=
  (R.cone_continuous hd).div (hd.continuous.comp (R.normal_continuous hd hp))
    (fun x => (ht_pos hd (Gauge.normal_ne hd (R.ne_zero x))).ne')

omit [FiniteDimensional ℝ X] in
theorem area_formula (hd : Window D) (x : X) :
    R.area D x = R.sphericalJac x * (‖Gauge.gradient D (R.u x)‖ /
      (rate D (R.u x)) ^ (Fintype.card I + 1)) := by
  have hn := ht_pos hd (Gauge.normal_ne hd (R.ne_zero x))
  rw [area,coneJac,radius,normal,Gauge.gradient,normalized,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hn),Gauge.unit hd (R.ne_zero x),mul_one,inv_pow]
  simp only [div_eq_mul_inv,mul_assoc,mul_comm]

end NormalChart
end Paper
end
