module

public import Paper.BandSlopes

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {K L D : Set X} {μ : Measure X} [μ.IsAddHaarMeasure]

local notation "d" => Module.finrank ℝ X

namespace Sections
open ConvexVol.Radial Metric SupportSets CutFamily
variable {P Q R : Set X} {s γ ε η a b α β r : ℝ} {N : ℕ} [NeZero N] {U : Rotation X N}
    {u x y z : X}

namespace Coordinate
open WithLp Compound DirectionsLemma
variable {k m n : ℕ} {v : Fin k → X} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y]

open Module
variable {G : Generators K L} {C : Split X k m}

namespace Band
variable (B : Band G)

open Homogeneous
open scoped MatrixOrder
variable {p q : Param B.k} {j : ℕ} {w : Rn B.m}

/-! ## A measurable inverse of the slope on a piece and its support coordinates -/

def decode := Function.extend B.label (fun t : B.M => (t:X)) (fun _ => (0:X))

def horizontal (p : Param B.k) (w : Rn B.m) :=
  B.split.B.proj (B.record (B.decode w) p)

def lifted (p : Param B.k) (w : Rn B.m) :=
  B.split.slice.proj (B.record (B.decode w) p)

theorem decode_measurable : Measurable B.decode :=
  B.embedding.measurable_extend measurable_subtype_coe measurable_const

theorem horizontal_measurable (p : Param B.k) : Measurable (B.horizontal p) :=
  B.split.B.proj.continuous_of_finiteDimensional.measurable.comp
    (B.measurable_lift B.decode_measurable measurable_const)

omit [BorelSpace X]

theorem decode_slope (hu : u ∈ B.M) : B.decode (B.split.slope u) = u :=
  (show Function.Injective B.label from fun _ _ he => Subtype.ext
    (B.injective (Subtype.property _) (Subtype.property _) he)).extend_apply _ _ ⟨u,hu⟩

theorem slope_decode (hw : w ∈ B.labels) : B.decode w ∈ B.M ∧ B.split.slope (B.decode w) = w := by
  obtain ⟨u,hu,rfl⟩ := hw
  rw [B.decode_slope hu]
  exact ⟨hu,rfl⟩

theorem lift_face (hw : w ∈ B.closedLabels p) :
    face (B.sliceAt p) (B.chart.direction w) = {B.lifted p w} := by
  obtain ⟨u,hu,rfl⟩ := hw
  rw [B.chart_direction,lifted,B.decode_slope hu.1,record,dite_eq_left hu.1]
  exact (B.at_point (B.axes hu.1).some hu).unique

theorem lift_proj (hw : w ∈ B.closedLabels p) :
    B.chart.F.proj '' face (B.sliceAt p) (B.chart.direction w) = {B.horizontal p w} := by
  rw [B.lift_face hw,image_singleton]
  rfl

theorem lift_gradient (hw : w ∈ B.closedLabels p) :
    B.horizontal p w ∈ B.chart.base (B.sliceAt p) ∧
    B.chart.grad (B.sliceAt p) (B.horizontal p w) = w := by
  obtain ⟨_,hu,_⟩ := (show ∃ u ∈ B.valid p, B.split.slope u = w from hw)
  have he := B.chart.gradient_fiber (B.regular ⟨_,hu⟩) w
  rw [B.lift_proj hw] at he
  exact (Set.ext_iff.mp he _).mpr rfl

theorem lift_graph (hw : w ∈ B.closedLabels p) :
    B.chart.graph (B.sliceAt p) (B.horizontal p w) = B.lifted p w := by
  obtain ⟨_,hu,_⟩ := (show ∃ u ∈ B.valid p, B.split.slope u = w from hw)
  have hs : B.lifted p w ∈ face (B.sliceAt p) (B.chart.direction w) := by
    rw [B.lift_face hw]; exact mem_singleton _
  have ht : 0 < ⟪B.chart.direction w,B.chart.e⟫ := by
    rw [real_inner_comm,Upper.direction,B.chart.normal.last]
    exact zero_lt_one
  exact B.chart.graph_eq (B.regular ⟨_,hu⟩).toSolid ht hs

end Band

end Coordinate

end Sections
end Paper
end
