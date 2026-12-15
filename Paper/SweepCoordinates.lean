module

public import Paper.InverseSweep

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

/-! ## The radial space-time coordinates -/

def path (K L : Set Y) (z : ℝ × X) := R.ray (blend K L z.1) z.2

def radialSlab (K L : Set Y) (T : ℝ) :=
  {z : ℝ × X | z.1 ∈ Ioo (0:ℝ) T ∧ z.2 ∈ R.contactDomain (blend K L z.1) L}

def recordPos (K L : Set Y) (y : Y) := (time K L y,R.angle y)

structure Track (K L : Set Y) (T : ℝ) : Prop extends Tube K L T where
  pole : rate K R.pole ≤ rate L R.pole
  bounds : ∃ a c M, Control K L T a c M

namespace Track
variable {R} (h : R.Track K L T)
include h

omit [Nontrivial Y] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ X] in
theorem in_interval (hz : z ∈ R.radialSlab K L T) : z.1 ∈ Ico (0:ℝ) 1 :=
  h.toTube.in_bounds (Ioo_subset_Icc_self hz.1)

omit [FiniteDimensional ℝ X]

theorem hit (hz : z ∈ R.radialSlab K L T) : Hit K L (R.path K L z) z.1 :=
  ⟨h.in_interval hz,R.ray_boundary (h.toTube.window (h.in_interval hz)) z.2,hz.2⟩

theorem into : MapsTo (R.path K L) (R.radialSlab K L T) (Sweep.region K L T) :=
  fun _ hz => h.toTube.region_of_hit (h.hit hz) hz.1

theorem time_path (hz : z ∈ R.radialSlab K L T) : time K L (R.path K L z) = z.1 :=
  h.toTube.time_eq (h.hit hz)

theorem normal_path (hz : z ∈ R.radialSlab K L T) :
    Sweep.outward K L (R.path K L z) = R.normal (blend K L z.1) z.2 := by
  rw [Sweep.outward,h.time_path hz]
  obtain ⟨a,ha⟩ := h.toTube.ball (h.in_interval hz)
  exact R.normal_ray (h.toTube.window (h.in_interval hz)) ha z.2

theorem inverse (hz : z ∈ R.radialSlab K L T) : R.recordPos K L (R.path K L z) = z :=
  Prod.ext (h.time_path hz) (R.angle_ray (h.toTube.window (h.in_interval hz)) z.2)

theorem avoids (hy : y ∈ Sweep.region K L T) : ‖y‖⁻¹ • y ≠ R.pole :=
  R.radial_avoid h.first h.second (Ico_subset_Icc_self (h.toTube.occurs hy).2.1)
    h.pole (h.toTube.occurs hy).2.2.1 hy.1.1

theorem recovers (hy : y ∈ Sweep.region K L T) : R.path K L (R.recordPos K L y) = y := by
  have hh := (h.toTube.occurs hy).2
  exact (R.ray_angle (h.toTube.window hh.1) (h.toTube.nonzero hy) (h.avoids hy)).trans
    (Gauge.project_eq (h.toTube.window hh.1) hh.2.1)

theorem records : MapsTo (R.recordPos K L) (Sweep.region K L T) (R.radialSlab K L T) := by
  intro y hy
  refine ⟨(h.toTube.occurs hy).1,?_⟩
  change R.path K L (R.recordPos K L y) ∈ interior L
  rw [h.recovers hy]
  exact hy.1.1

theorem onto : R.path K L '' R.radialSlab K L T = Sweep.region K L T :=
  Subset.antisymm h.into.image_subset fun _ hy => ⟨_,h.records hy,h.recovers hy⟩

theorem injective : InjOn (R.path K L) (R.radialSlab K L T) :=
  LeftInvOn.injOn (f₁':=R.recordPos K L) fun _ hz => h.inverse hz

end Track

end NormalChart
end Paper
end
