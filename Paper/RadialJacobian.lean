module

public import Paper.SphericalJacobian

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

/-! ## Derivative of the radial graph and the cone substitution -/

omit [FiniteDimensional ℝ X]

theorem radius_C1 (hd : Window D) (hp : Padded D a) : ContDiff ℝ 1 (R.radius D) := by
  have hg : ContDiff ℝ 1 (fun x => rate D (R.u x)) :=
    (Gauge.C1 hd hp).comp_contDiff (R.smooth.of_le (by simp)) (fun x => R.ne_zero x)
  exact hg.inv (fun x => (rate_pos hd (R.ne_zero x)).ne')

theorem ray_C1 (hd : Window D) (hp : Padded D a) : ContDiff ℝ 1 (R.ray D) :=
  (R.radius_C1 hd hp).smul (R.smooth.of_le (by simp))

theorem ray_smooth (hd : Window D) (hs : SmoothBody D) : ContDiff ℝ ∞ (R.ray D) := by
  have hg : ContDiff ℝ ∞ (fun x => rate D (R.u x)) :=
    contDiff_iff_contDiffAt.mpr fun x =>
      (hs.smooth_gauge hd (R.ne_zero x)).comp x R.smooth.contDiffAt
  exact (hg.inv (fun x => (rate_pos hd (R.ne_zero x)).ne')).smul R.smooth

theorem ray_deriv (hd : Window D) (hp : Padded D a) (x v : X) :
    fderiv ℝ (R.ray D) x v = fderiv ℝ (R.radius D) x v • R.u x +
      R.radius D x • fderiv ℝ R.u x v := by
  have hh := (((R.radius_C1 hd hp).differentiable (by simp) x).hasFDerivAt.smul
    (R.smooth.differentiable (by simp) x).hasFDerivAt).fderiv
  change fderiv ℝ (R.radius D • R.u) x v = _
  rw [hh,add_comm]
  rfl

theorem ray_tangent (hd : Window D) (hp : Padded D a) (x v : X) :
    ⟪R.normal D x,fderiv ℝ (R.ray D) x v⟫ = 0 := by
  have hd' := (Gauge.derivative hd hp (R.ray_ne hd x)).comp x
    ((R.ray_C1 hd hp).differentiable (by simp) x).hasFDerivAt
  rw [show rate D ∘ R.ray D = fun _ => 1 from funext fun z =>
    project_unit hd (R.ne_zero z)] at hd'
  have h := congrArg (fun L : X →L[ℝ] ℝ => L v) (hd'.unique (hasFDerivAt_const _ x))
  change ⟪Gauge.gradient D (R.ray D x),fderiv ℝ (R.ray D) x v⟫ = 0 at h
  rw [Gauge.gradient,R.normal_ray hd hp,normalized,real_inner_smul_left] at h
  exact (mul_eq_zero.mp h).resolve_left
    (inv_ne_zero (ht_pos hd (Gauge.normal_ne hd (R.ne_zero x))).ne')

theorem ray_volume (hd : Window D) (hp : Padded D a) (x : X) :
    |R.signedVolume (R.ray D x) (fun i => fderiv ℝ (R.ray D) x (R.e i))| =
      R.coneJac D x := by
  have h := R.radial_scale (R.u x) (R.tangentMap x) (R.radius D x) (R.radius D x)
    (fun i => fderiv ℝ (R.radius D) x (R.e i))
  simp_rw [R.ray_deriv hd hp]
  change |R.signedVolume (R.radius D x • R.u x)
    (fun i => _ + R.radius D x • R.tangentMap x i)| = _
  rw [h,abs_mul,← pow_succ,abs_of_pos (pow_pos (R.radius_pos hd x) _)]
  rfl

theorem cone_deriv (hd : Window D) (hp : Padded D a) (z w : ℝ × X) :
    fderiv ℝ (R.cone D) z w =
      w.1 • R.ray D z.2 + z.1 • fderiv ℝ (R.ray D) z.2 w.2 := by
  have hh := ((hasFDerivAt_fst (𝕜:=ℝ)).smul
    (((R.ray_C1 hd hp).differentiable (by simp) z.2).hasFDerivAt.comp z
      (hasFDerivAt_snd (𝕜:=ℝ)))).fderiv
  change fderiv ℝ ((Prod.fst : ℝ × X → ℝ) • (R.ray D ∘ (Prod.snd : ℝ × X → X))) z w = _
  rw [hh,add_comm]
  rfl

theorem cone_jac (hd : Window D) (hp : Padded D a) (hs : 0 ≤ z.1) :
    R.jac (fderiv ℝ (R.cone D) z) = z.1 ^ Fintype.card I * R.coneJac D z.2 := by
  rw [R.jac_columns]
  simp only [R.cone_deriv hd hp,one_smul,map_zero,smul_zero,add_zero,zero_smul,zero_add]
  rw [R.spatial_scale,abs_mul,abs_of_nonneg (pow_nonneg hs _),mul_comm,R.ray_volume hd hp]

end NormalChart
end Paper
end
