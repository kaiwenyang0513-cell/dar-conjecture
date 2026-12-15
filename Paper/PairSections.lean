module

public import Paper.BandFamily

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

/-! ## Support points of positive combinations of two sections -/

def overlap (p q : Param B.k) := B.innerLabels p ∩ B.innerLabels q

theorem overlap_measurable (p q : Param B.k) : MeasurableSet (B.overlap p q) :=
  (B.inner_measurable p).inter (B.inner_measurable q)

omit [BorelSpace X]

theorem overlap_bounded (p q : Param B.k) : Bornology.IsBounded (B.overlap p q) :=
  B.bounded_labels.subset (inter_subset_left.trans
    ((B.inner_subset p).trans (B.closed_subset p)))

theorem overlap_point (hw : w ∈ B.overlap p q) :
    ∃ u ∈ B.active p, u ∈ B.active q ∧ B.split.slope u = w := by
  obtain ⟨⟨u,hu,rfl⟩,v,hv,he⟩ := hw
  obtain rfl := B.injective hv.1 hu.1 he
  exact ⟨_,hu,hv,rfl⟩

theorem paired (hw : w ∈ B.overlap p q) (c : Fin 2 → ℝ) (hc : ∀ i, 0 < c i) :
    w ∈ B.innerLabels (Family.pair p q c) ∧
    face (c 0 • B.sliceAt p + c 1 • B.sliceAt q) (B.chart.direction w) =
      face (B.sliceAt (Family.pair p q c)) (B.chart.direction w) := by
  obtain ⟨u,hu,hv,rfl⟩ := B.overlap_point hw
  have ht : u ∈ B.active (Family.pair p q c) := ⟨hu.1,(G.cone _ _).add
    ((G.cone _ _).scale hu.2 (hc 0)) ((G.cone _ _).scale hv.2 (hc 1))⟩
  obtain ⟨A⟩ := B.axes hu.1
  have ha := ((B.at_point A (B.active_valid _ hu)).smul (hc 0)).add
    ((B.at_point A (B.active_valid _ hv)).smul (hc 1))
  have hb := B.at_point A (B.active_valid _ ht)
  rw [Family.pair,map_add,map_smul,map_smul] at hb
  refine ⟨⟨u,ht,rfl⟩,?_⟩
  rw [B.chart_direction]
  exact ha.unique.trans hb.unique.symm

theorem valid_pair (h : (B.overlap p q).Nonempty) :
    (B.valid p).Nonempty ∧ (B.valid q).Nonempty := by
  obtain ⟨w,hw⟩ := h
  obtain ⟨u,hu,hv,_⟩ := B.overlap_point hw
  exact ⟨⟨u,B.active_valid _ hu⟩,⟨u,B.active_valid _ hv⟩⟩

end Band

end Coordinate

end Sections
end Paper
end
