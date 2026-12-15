module

public import Paper.FiberTransfer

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

/-! ## Velocity in the affine face coordinates, with free coordinates fixed -/

def velocity (γ : ℝ) (u : Y) := B.record u (-γ,1,0)

theorem velocity_meas (γ : ℝ) : Measurable (B.velocity γ) :=
  B.measurable_lift measurable_id measurable_const

omit [BorelSpace Y] in
theorem location_shift (γ : ℝ) (u : Y) (z : ℝ × Rn B.k) (r : ℝ) :
    B.location γ u (z.1+r,z.2) = B.location γ u z + r • B.velocity γ u := by
  have he : timeline γ (z.1+r,z.2) = timeline γ z + r • (-γ,1,0) := by
    ext <;> simp [timeline]
    ring
  rw [location,he,map_add,map_smul]
  rfl

variable [Nontrivial Y] {a c M : ℝ}

omit [BorelSpace Y] in
theorem velocity_equations (h : Control (γ • K) L T a c M) (hγ : 0 < γ)
    (hz : z ∈ B.cellDomain γ T u)
    (hd : DifferentiableAt ℝ (gradient (γ • K) L) (B.location γ u z)) :
    ⟪u,B.velocity γ u⟫ = Paper.gap (γ • K) L u ∧
    fderiv ℝ (gradient (γ • K) L) (B.location γ u z) (B.velocity γ u) = 0 := by
  have hc := B.fiber h.toTube hγ u
  have hn : ∀ᶠ r : ℝ in 𝓝 0, (z.1+r,z.2) ∈ B.cellDomain γ T u := by
    apply (show Continuous (fun r : ℝ => (z.1+r,z.2)) by fun_prop).continuousAt.eventually
    exact hc.opened.mem_nhds (by simpa)
  have he : HasLineDerivAt ℝ (time (γ • K) L) 1 (B.location γ u z) (B.velocity γ u) := by
    apply ((hasDerivAt_id (0:ℝ)).const_add z.1).congr_of_eventuallyEq
    filter_upwards [hn] with r hr
    rw [← B.location_shift]
    exact h.toTube.time_eq (B.location_hit h.toTube hγ hr)
  have hg : HasLineDerivAt ℝ (gradient (γ • K) L) 0 (B.location γ u z) (B.velocity γ u) := by
    apply (hasDerivAt_const (0:ℝ) (gradient (γ • K) L (B.location γ u z))).congr_of_eventuallyEq
    filter_upwards [hn] with r hr
    rw [← B.location_shift]
    exact hc.same _ hz _ hr
  have hi := ((h.derivative (hc.inside hz)).hasLineDerivAt _).unique he
  have hp := h.toTube.gap_pos (hc.inside hz)
  rw [innerSL_apply_apply,gradient,real_inner_smul_left,inv_mul_eq_div,div_eq_iff hp.ne',
    one_mul,B.location_normal h.toTube hγ hz] at hi
  exact ⟨hi,(hd.hasFDerivAt.hasLineDerivAt _).unique hg⟩

end Sections.Coordinate.Band
end Paper
end
