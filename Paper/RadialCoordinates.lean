module

public import Paper.FrameVolume
public import Paper.RadialDerivative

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

/-! ## A single chart of radial directions -/

def radius (D : Set Y) (x : X) := (rate D (R.u x))⁻¹

def ray (D : Set Y) (x : X) := project D (R.u x)

def angle (y : Y) := R.proj (‖y‖⁻¹ • y)

def normal [Nontrivial Y] (D : Set Y) (x : X) := Gauge.normal D (R.u x)

def contactDomain (D L : Set Y) := {x | R.ray D x ∈ interior L}

def sphericalJac (x : X) := |R.signedVolume (R.u x) (R.tangentMap x)|

def coneJac (D : Set Y) (x : X) :=
  R.sphericalJac x * R.radius D x ^ (Fintype.card I + 1)

def area [Nontrivial Y] (D : Set Y) (x : X) := R.coneJac D x / ht D (R.normal D x)

def cone (D : Set Y) (z : ℝ × X) := z.1 • R.ray D z.2

omit [FiniteDimensional ℝ X]

omit [FiniteDimensional ℝ Y] in
theorem angle_smul (y : Y) (ha : 0 < a) : R.angle (a • y) = R.angle y := by
  rw [angle,angle,norm_smul,Real.norm_eq_abs,abs_of_pos ha,_root_.mul_inv_rev,smul_smul,
    mul_assoc,inv_mul_cancel₀ ha.ne',mul_one]

omit [FiniteDimensional ℝ Y] in
theorem angle_unit (x : X) : R.angle (R.u x) = x := by
  rw [angle,R.unit,inv_one,one_smul,R.inverse]

omit [FiniteDimensional ℝ Y] in
theorem angle_smooth (hy : y ≠ 0) (he : ‖y‖⁻¹ • y ≠ R.pole) :
    ContDiffAt ℝ ∞ R.angle y :=
  (R.proj_smooth _ (norm_smul_inv_norm (𝕜:=ℝ) hy) he).comp y
    (f:=fun w : Y => ‖w‖⁻¹ • w)
    (((contDiffAt_id.norm ℝ hy).inv (norm_ne_zero_iff.mpr hy)).smul contDiffAt_id)

theorem radius_pos (hd : Window D) (x : X) : 0 < R.radius D x :=
  inv_pos.mpr (rate_pos hd (R.ne_zero x))

theorem ray_continuous (hd : Window D) : Continuous (R.ray D) :=
  continuous_iff_continuousAt.mpr fun x =>
    (Gauge.continuous_project hd (R.ne_zero x)).comp R.smooth.continuous.continuousAt

variable [Nontrivial Y]

theorem ray_boundary (hd : Window D) (x : X) : R.ray D x ∈ frontier D :=
  Gauge.projected hd (R.ne_zero x)

theorem ray_ne (hd : Window D) (x : X) : R.ray D x ≠ 0 :=
  fun h => (R.ray_boundary hd x).2 (h.symm ▸ hd.zero)

theorem normal_unit (hd : Window D) (x : X) : ‖R.normal D x‖ = 1 :=
  Gauge.unit hd (R.ne_zero x)

theorem ray_face (hd : Window D) (x : X) : R.ray D x ∈ face D (R.normal D x) :=
  (Gauge.normal_spec hd (R.ne_zero x)).2

theorem normal_ray (hd : Window D) (hp : Padded D a) (x : X) :
    Gauge.normal D (R.ray D x) = R.normal D x :=
  Sections.normal_at hd hp (R.normal_unit hd x) (R.ray_face hd x)

theorem normal_continuous (hd : Window D) (hp : Padded D a) : Continuous (R.normal D) :=
  continuous_iff_continuousAt.mpr fun x =>
    (Gauge.normal_cont hd hp (R.ne_zero x)).comp R.smooth.continuous.continuousAt

omit [Nontrivial Y] in
theorem contact_open (hd : Window D) (L : Set Y) : IsOpen (R.contactDomain D L) :=
  isOpen_interior.preimage (R.ray_continuous hd)

theorem contact_iff (hd : Window D) (hl : Window L) (x : X) :
    x ∈ R.contactDomain D L ↔ rate L (R.u x) < rate D (R.u x) := by
  have hh := rate_pos hd (R.ne_zero x)
  change project D (R.u x) ∈ interior L ↔ _
  rw [Gauge.inside hl,project,rate_hom hl (inv_pos.mpr hh).le,inv_mul_lt_iff₀ hh,mul_one]

omit [Nontrivial Y] in
theorem angle_ray (hd : Window D) (x : X) : R.angle (R.ray D x) = x :=
  (R.angle_smul (R.u x) (R.radius_pos hd x)).trans (R.angle_unit x)

theorem ray_angle (hd : Window D) (hy : y ≠ 0) (he : ‖y‖⁻¹ • y ≠ R.pole) :
    R.ray D (R.angle y) = project D y := by
  have hu : R.u (R.angle y) = ‖y‖⁻¹ • y := R.inverse_unit _ (norm_smul_inv_norm (𝕜:=ℝ) hy) he
  rw [ray,hu,
    project_smul hd (inv_pos.mpr (norm_pos_iff.mpr hy))]

end NormalChart
end Paper
end
