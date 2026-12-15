module

public import Paper.PullMeasurability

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

/-! ## The radial graph and its inverse on a tangent plane -/

def back (D : Set Y) (x : X) := (fderiv ℝ R.angle (R.ray D x)).comp
  (tangentProj (R.normal D x))

omit [FiniteDimensional ℝ X]

omit [Nontrivial Y] in
theorem ray_direction (hd : Window D) (x : X) :
    ‖R.ray D x‖⁻¹ • R.ray D x = R.u x := by
  change ‖R.radius D x • R.u x‖⁻¹ • (R.radius D x • R.u x) = R.u x
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (R.radius_pos hd x),R.unit,mul_one,
    inv_smul_smul₀ (R.radius_pos hd x).ne']

theorem angle_at (hd : Window D) (x : X) : ContDiffAt ℝ ∞ R.angle (R.ray D x) :=
  R.angle_smooth (R.ray_ne hd x) ((R.ray_direction hd x).trans_ne (R.avoid x))

theorem ray_immersive (hd : Window D) (hp : Padded D a) (x : X) :
    Function.Injective (fderiv ℝ (R.ray D) x) := by
  have he := fderiv_comp x ((R.angle_at hd x).differentiableAt (by simp))
    ((R.ray_C1 hd hp).differentiable (by simp) x)
  rw [show R.angle ∘ R.ray D = id from funext (R.angle_ray hd),fderiv_id] at he
  exact Function.LeftInverse.injective (g:=fderiv ℝ R.angle (R.ray D x)) fun v =>
    (congrArg (fun L : X →L[ℝ] X => L v) he).symm

theorem ray_equiv (hd : Window D) (x : X) :
    R.ray D ∘ R.angle =ᶠ[𝓝 (R.ray D x)] project D := by
  have hn := R.ray_ne hd x
  have hc : ContinuousAt (fun y : Y => ‖y‖⁻¹ • y) (R.ray D x) :=
    (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hn)).smul continuousAt_id
  filter_upwards [eventually_ne_nhds hn,hc.eventually (eventually_ne_nhds
    ((R.ray_direction hd x).trans_ne (R.avoid x)))] with y hy he
  exact R.ray_angle hd hy he

theorem right_inverse (hd : Window D) (hp : Padded D a) (x : X) :
    (fderiv ℝ (R.ray D) x).comp (R.back D x) = tangentProj (R.normal D x) := by
  have hh := fderiv_comp (R.ray D x)
    ((R.ray_C1 hd hp).differentiable (by simp) (R.angle (R.ray D x)))
    ((R.angle_at hd x).differentiableAt (by simp))
  rw [(R.ray_equiv hd x).fderiv_eq,R.angle_ray hd x] at hh
  ext w
  rw [back,← ContinuousLinearMap.comp_assoc,← hh,ContinuousLinearMap.comp_apply]
  exact (radial_derivative hd hp (R.ray_boundary hd x)).2 _ (by
    rw [R.normal_ray hd hp,tangent_orthogonal (R.normal_unit hd x)])

theorem project_tangent (hd : Window D) (hp : Padded D a) (x : X) :
    (tangentProj (R.normal D x)).comp (fderiv ℝ (R.ray D) x) = fderiv ℝ (R.ray D) x := by
  ext v
  rw [ContinuousLinearMap.comp_apply,tangent_apply,R.ray_tangent hd hp,zero_smul,sub_zero]

theorem normal_deriv (hd : Window D) (hp : Padded D a)
    (hh : DifferentiableAt ℝ (Gauge.normal D) (R.ray D x)) :
    fderiv ℝ (R.normal D) x = (shape D (R.normal D x) (R.ray D x)).comp
      (fderiv ℝ (R.ray D) x) := by
  have he : R.normal D = Gauge.normal D ∘ R.ray D := (funext (R.normal_ray hd hp)).symm
  conv_lhs => rw [he,fderiv_comp x hh ((R.ray_C1 hd hp).differentiable (by simp) x)]
  rw [shape,ContinuousLinearMap.comp_assoc,R.project_tangent hd hp]

end NormalChart
end Paper
end
