module

public import Paper.SweepCoordinates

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

namespace Track
variable {R} (h : R.Track K L T)
include h

/-! ## Inverting the differential of the radial space-time chart -/

omit [FiniteDimensional ℝ X] in
theorem smooth (hy : y ∈ Sweep.region K L T) : ContDiffAt ℝ 1 (R.recordPos K L) y := by
  obtain ⟨a,c,M,hc⟩ := h.bounds
  exact (hc.C1.contDiffAt (h.toTube.opened.mem_nhds hy)).prodMk
    ((R.angle_smooth (h.toTube.nonzero hy) (h.avoids hy)).of_le (by simp))

omit [FiniteDimensional ℝ X] in
theorem differential (hy : y ∈ Sweep.region K L T) (w : Y) :
    fderiv ℝ (R.recordPos K L) y w =
      (⟪Sweep.gradient K L y,w⟫,fderiv ℝ R.angle y w) := by
  obtain ⟨a,c,M,hc⟩ := h.bounds
  have hd := (hc.derivative hy).prodMk
    ((R.angle_smooth (h.toTube.nonzero hy) (h.avoids hy)).differentiableAt (by simp)).hasFDerivAt
  exact DFunLike.congr_fun (show fderiv ℝ (R.recordPos K L) y = _ from hd.fderiv) w

omit [FiniteDimensional ℝ X] in
theorem angle_kernel (hz : z ∈ R.radialSlab K L T)
    (hu : ⟪R.normal (blend K L z.1) z.2,w⟫ = 0)
    (hw : fderiv ℝ R.angle (R.path K L z) w = 0) : w = 0 := by
  obtain ⟨a,ha⟩ := h.toTube.ball (h.in_interval hz)
  have he := DFunLike.congr_fun (R.right_inverse (h.toTube.window (h.in_interval hz)) ha z.2) w
  rw [ContinuousLinearMap.comp_apply,back,ContinuousLinearMap.comp_apply,tangent_apply,
    hu,zero_smul,sub_zero] at he
  rw [path] at hw
  rw [hw,map_zero] at he
  exact he.symm

omit [FiniteDimensional ℝ X] in
theorem rank (hy : y ∈ Sweep.region K L T) :
    Function.Injective (fderiv ℝ (R.recordPos K L) y) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  rw [h.differential hy,Prod.mk_eq_zero] at hw
  apply h.angle_kernel (h.records hy)
  · have hu := hw.1
    rw [Sweep.gradient,real_inner_smul_left,inv_mul_eq_div,div_eq_zero_iff,
      or_iff_left (h.toTube.gap_pos hy).ne'] at hu
    rw [← h.normal_path (h.records hy),h.recovers hy]
    exact hu
  rw [h.recovers hy]
  exact hw.2

theorem invert (hy : y ∈ Sweep.region K L T) :
    ContDiffAt ℝ 1 (R.path K L) (R.recordPos K L y) ∧
    Filter.map (R.recordPos K L) (𝓝 y) = 𝓝 (R.recordPos K L y) := by
  apply inverse_local (h.smooth hy) one_ne_zero (h.rank hy)
    R.toAmbient.symm.toLinearEquiv.finrank_eq
  filter_upwards [h.toTube.opened.mem_nhds hy] with w hw
  exact h.recovers hw

theorem opened : IsOpen (R.radialSlab K L T) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  rw [← h.inverse hz,← (h.invert (h.into hz)).2]
  exact Filter.mem_map.mpr (mem_of_superset (h.toTube.opened.mem_nhds (h.into hz)) h.records)

theorem path_C1 (hz : z ∈ R.radialSlab K L T) : ContDiffAt ℝ 1 (R.path K L) z := by
  have he := (h.invert (h.into hz)).1
  rwa [h.inverse hz] at he

end Track

end NormalChart
end Paper
end
