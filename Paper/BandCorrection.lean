module

public import Paper.FaceVelocity
public import Paper.NormalCorrection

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

open Equality Sections.Windows
open Coordinate Compound Sweep
namespace Sections.Coordinate.Band

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] {K L : Set Y} {G : Generators K L}
    (B : Band G) {u : Y} {γ T s t : ℝ} {z z' : ℝ × Rn B.k}

/-! ## The transpose of the normal correction on exterior powers -/

variable [Nontrivial Y] {a c M : ℝ} {J : Type*} [LinearOrder J] [Fintype J]
    (e : OrthonormalBasis J ℝ Y) {p : ℕ}

omit [Nontrivial Y] in
theorem correction_meas (h : Tube (γ • K) L T) :
    Measurable fun u => correction (γ • K) L u (B.velocity γ u) := by
  have hg := (NormalChart.area_speed_cont h.first h.second).measurable.inv
  have hm := ((ContinuousLinearMap.smulRightL ℝ Y Y).continuous₂.measurable.comp
    ((((innerSL ℝ).continuous.measurable.comp (B.velocity_meas γ))).prodMk measurable_id))
  exact hg.smul (measurable_const.sub (hg.smul hm))

omit [BorelSpace Y] in
theorem pull_correction (h : Control (γ • K) L T a c M) (hγ : 0 < γ)
    (hz : z ∈ B.cellDomain γ T u)
    (hd : DifferentiableAt ℝ (gradient (γ • K) L) (B.location γ u z))
    (b : Idx J p → ℝ) :
    pullVector e.toBasis e.toBasis
      (fderiv ℝ (Sweep.outward (γ • K) L) (B.location γ u z))
      (pullVector e.toBasis e.toBasis (correction (γ • K) L u (B.velocity γ u)) b) =
      tensor e (γ • K) L p (B.location γ u z) *ᵥ b := by
  have hx := (B.fiber h.toTube hγ u).inside hz
  obtain ⟨hv,hh⟩ := B.velocity_equations h hγ hz hd
  have he := B.location_normal h.toTube hγ hz
  have hi := h.corrected hx hd (v:=B.velocity γ u) (by rw [he];exact hv) hh
  rw [he] at hi
  rw [← pull_comp,hi,pullVector]
  have hp := lift_psd p (h.positive e hx hd)
  exact congrArg (fun A => A *ᵥ b) (isHermitian_iff_isSymm.mp hp.isHermitian).eq

end Sections.Coordinate.Band
end Paper
end
