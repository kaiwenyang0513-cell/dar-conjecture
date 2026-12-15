module

public import Paper.RoundedSections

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

omit [BorelSpace X]

/-! ## One fixed section for each vector of the rational basis -/

def valid (p : Param B.k) := {u ∈ B.M | G.inside p.1 p.2.1 ∧
    p.2.2 ∈ G.closedFace u B.split.project p.1 p.2.1}

def active (p : Param B.k) := {u ∈ B.M | p ∈ G.region u B.split.project}

def sliceAt (p : Param B.k) := B.split.sectionBody G p

def fixed (i : Fin (B.k+2)) := B.sliceAt (B.base.val i)

def total := ∑ i, B.fixed i

def mix (c : Fin (B.k+2) → ℝ) := ∑ i, c i • B.fixed i

def coordinates (p : Param B.k) := B.base.val.equivFun p

def slopeAt (u : X) := Split.vertical (B.split.slope u)

def position {u : X} (A : G.Axes u B.split.project) :=
  B.split.slice.proj.comp A.lift.toLinearMap

theorem active_valid (p : Param B.k) : B.active p ⊆ B.valid p :=
  fun _ h => ⟨h.1,h.2.1,interior_subset h.2.2⟩

theorem basis_valid (hu : u ∈ B.M) (i : Fin (B.k+2)) : u ∈ B.valid (B.base.val i) :=
  B.active_valid _ ⟨hu,B.samples hu i⟩

theorem at_point (A : G.Axes u B.split.project)
    {p : Param B.k} (h : u ∈ B.valid p) :
    Supports (B.sliceAt p) (B.slopeAt u) (B.position A p) := by
  have hu := B.unit h.1
  have hd := B.direction h.1
  obtain ⟨hs,hp⟩ := B.split.section_regular (p:=p) h.2.1 hu hd h.2.2
  exact ⟨⟨hs,hp⟩,B.split.singleton_face (p:=p) h.2.1 hu hd h.2.2 A⟩

theorem fixed_support (A : G.Axes u B.split.project) (hu : u ∈ B.M) (i : Fin (B.k+2)) :
    Supports (B.fixed i) (B.slopeAt u) (B.position A (B.base.val i)) :=
  B.at_point A (B.basis_valid hu i)

theorem total_support (A : G.Axes u B.split.project) (hu : u ∈ B.M) :
    Supports B.total (B.slopeAt u) (∑ i, B.position A (B.base.val i)) :=
  Supports.sum (B.fixed_support A hu)

theorem mix_support (A : G.Axes u B.split.project) (hu : u ∈ B.M)
    {c : Fin (B.k+2) → ℝ} (hc : ∀ i, 0 < c i) :
    Supports (B.mix c) (B.slopeAt u) (∑ i, c i • B.position A (B.base.val i)) :=
  Supports.sum fun i => (B.fixed_support A hu i).smul (hc i)

end Band

end Coordinate

end Sections
end Paper
end
