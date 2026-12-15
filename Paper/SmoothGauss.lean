module

public import Paper.RadialNormalEnergy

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

/-! ## The smooth normal map on a radial chart -/

omit [FiniteDimensional ℝ X]
theorem gradient_ne (hd : Window D) (hy : y ≠ 0) : Gauge.gradient D y ≠ 0 := by
  intro h
  have he := Gauge.pairing hd hy
  rw [h,inner_zero_left] at he
  exact (rate_pos hd hy).ne he

theorem gradient_norm (hd : Window D) (hy : y ≠ 0) :
    ‖Gauge.gradient D y‖ = (ht D (Gauge.normal D y))⁻¹ := by
  rw [Gauge.gradient,normalized,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (ht_pos hd (Gauge.normal_ne hd hy))),Gauge.unit hd hy,mul_one]

theorem gradient_normal (hd : Window D) (hy : y ≠ 0) :
    unitize (Gauge.gradient D y) = Gauge.normal D y := by
  rw [unitize,gradient_norm hd hy,inv_inv,Gauge.gradient,normalized,
    smul_inv_smul₀ (ht_pos hd (Gauge.normal_ne hd hy)).ne']

theorem gradient_smooth (hd : Window D) (hs : SmoothBody D) (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ (Gauge.gradient D) y := by
  let B := (InnerProductSpace.toDual ℝ Y).symm.toContinuousLinearEquiv
  have hf : ContDiffAt ℝ ∞ (fun z => B (fderiv ℝ (rate D) z)) y :=
    B.contDiff.contDiffAt.comp y ((hs.smooth_gauge hd hy).fderiv_right (by simp))
  obtain ⟨a,ha⟩ := hs.padded
  refine hf.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hy] with z hz
  rw [(Gauge.derivative hd ha hz).fderiv]
  exact ((InnerProductSpace.toDual ℝ Y).symm_apply_apply _).symm

theorem gauss_smooth (hd : Window D) (hs : SmoothBody D) (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ (Gauge.normal D) y := by
  have hn := gradient_ne hd hy
  have hg := gradient_smooth hd hs hy
  refine (((hg.norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).smul hg).congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hy] with z hz
  exact (gradient_normal hd hz).symm

theorem normal_smooth (hd : Window D) (hs : SmoothBody D) : ContDiff ℝ ∞ (R.normal D) :=
  contDiff_iff_contDiffAt.mpr fun x => (gauss_smooth hd hs (R.ne_zero x)).comp x R.smooth.contDiffAt

theorem normal_same_ray (hd : Window D) (hp : Padded D a) (hy : y ≠ 0)
    (hc : 0 < c) : Gauge.normal D (c • y) = Gauge.normal D y := by
  have hn := smul_ne_zero hc.ne' hy
  have h := (Gauge.normal_spec hd hn).2
  rw [project_smul hd hc] at h
  exact hp.unique hd.toSolid (Gauge.unit hd hn) (Gauge.unit hd hy) h (Gauge.normal_spec hd hy).2

theorem normal_angle (hd : Window D) (hp : Padded D a) (hy : y ≠ 0)
    (he : ‖y‖⁻¹ • y ≠ R.pole) : R.normal D (R.angle y) = Gauge.normal D y := by
  have hu : R.u (R.angle y) = ‖y‖⁻¹ • y := R.inverse_unit _ (norm_smul_inv_norm (𝕜:=ℝ) hy) he
  rw [normal,hu,normal_same_ray hd hp hy (inv_pos.mpr (norm_pos_iff.mpr hy))]

end NormalChart
end Paper
end
