module

public import Paper.GaugeBilinear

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

open Compound RegularGauge
variable {B C η δ : ℝ} {n : ℕ}

/-! ## The radial second fundamental form in terms of the Euclidean gauge Hessian -/

def block (f : Y → ℝ) (x : X) := Bochner.secondMatrix f (R.u x) (R.tangentMap x)

def factor (D : Set Y) (x : X) := R.radius D x * ht D (R.normal D x)

omit [FiniteDimensional ℝ X]

theorem factor_pos (hd : Window D) (x : X) : 0 < R.factor D x :=
  mul_pos (R.radius_pos hd x) (ht_pos hd (Gauge.normal_ne hd (R.ne_zero x)))

theorem factor_cont (hd : Window D) (hp : Padded D a) : Continuous (R.factor D) :=
  (R.radius_C1 hd hp).continuous.mul (hd.continuous.comp (R.normal_continuous hd hp))

theorem hess_second (hd : Window D) (hp : Padded D a)
    (hh : DifferentiableAt ℝ (fderiv ℝ (rate D)) (R.u x)) :
    R.second D x = R.factor D x • R.block (rate D) x := by
  have hg := gradient_deriv hd hp (R.ne_zero x) hh
  have hn : DifferentiableAt ℝ (Gauge.normal D) (R.u x) := by
    apply ((unit_derivative (NormalChart.gradient_ne hd (R.ne_zero x))).comp _ hg).differentiableAt.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds (R.ne_zero x)] with y hy
    exact (NormalChart.gradient_normal hd hy).symm
  ext i j
  change ⟪fderiv ℝ (R.ray D) x (R.e i), fderiv ℝ (Gauge.normal D ∘ R.u) x (R.e j)⟫ =
    R.factor D x * hess (rate D) (R.u x) (R.tangentMap x j) (R.tangentMap x i)
  rw [fderiv_comp _ hn (R.smooth.differentiable (by simp) _),
    ContinuousLinearMap.comp_apply,normal_pair hd hp (R.ne_zero x) hh _ _
      (R.ray_tangent hd hp _ _),R.ray_deriv hd hp,map_add,map_smul,map_smul,
      radial_kernel hd hp (R.ne_zero x) hh,smul_zero,zero_add,smul_eq_mul,factor]
  unfold tangentMap normal
  ring

omit [FiniteDimensional ℝ Y] [Nontrivial Y] in
theorem sphere_metric (i j : I) (x : X) :
    R.block (fun y => ‖y‖) x i j = ⟪R.tangentMap x j,R.tangentMap x i⟫ :=
  norm_hess (R.unit x) _ _ (R.tangent x (R.e j))

omit [Nontrivial Y] in
theorem sphere_positive (x : X) : (R.block (fun y => ‖y‖) x).PosDef := by
  have hs : SmoothBody (ballRef Y) := by
    simpa only [one_smul] using (Rotations.smooth_ball (X:=Y) zero_lt_one)
  have h := R.radii_positive hs x
  rw [radii,show ht (ballRef Y) = fun y => ‖y‖ from funext ball_height] at h
  exact h

end NormalChart
end Paper
end
