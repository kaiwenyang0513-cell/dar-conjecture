module

public import Paper.IntersectionCenters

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

namespace Nerve
variable {I E F G : Type*} [LinearOrder I] [Fintype I]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G] {s t : Finset I} {i j : I} {p n : ℕ}

open Metric
variable [Nonempty I] {N : ℕ} [NeZero N] {U : Rotation X N} {x y : X} {r : ℝ}
omit [MeasurableSpace X] [BorelSpace X]

namespace Caps
variable (A : Caps X I)
omit [FiniteDimensional ℝ X]

/-! ## Nested compact convex subsets of the intersections -/

def nodes (s : Finset I) :=
  A.node '' {t | s ⊆ t ∧ t ∈ A.complex.faces ∧ t.Nonempty}

def cell (s : Finset I) := convexHull ℝ (A.nodes s)
def core := ⋃ i, A.cell {i}
def space := ⋃ i, ball (A.c i) A.r

omit [LinearOrder I] in
theorem cell_compact (s : Finset I) : IsCompact (A.cell s) :=
  ((Set.toFinite _).image A.node).isCompact_convexHull ℝ

omit [LinearOrder I] [Fintype I] in
theorem cell_convex (s : Finset I) : Convex ℝ (A.cell s) := convex_convexHull _ _

omit [LinearOrder I] [Fintype I] in
theorem node_cell (hs : s ∈ A.complex.faces) (hn : s.Nonempty) : A.node s ∈ A.cell s :=
  subset_convexHull ℝ _ ⟨s,⟨Finset.Subset.refl _,hs,hn⟩,rfl⟩

omit [LinearOrder I] [Fintype I] in
theorem cell_mono (h : s ⊆ t) : A.cell t ⊆ A.cell s := by
  apply convexHull_mono
  exact image_mono fun _ hu => ⟨h.trans hu.1,hu.2⟩

omit [LinearOrder I] [Fintype I] in
theorem cell_region (s : Finset I) : A.cell s ⊆ A.region s := by
  refine convexHull_min ?_ (A.convex_region _)
  rintro _ ⟨t,⟨ht,hf,hn⟩,rfl⟩ i hi
  exact (A.node_mem hf hn).1 i (ht hi)

omit [LinearOrder I] in
theorem compact : IsCompact A.core := isCompact_iUnion fun _ => A.cell_compact _

omit [InnerProductSpace ℝ X] [Nonempty I] [LinearOrder I] [Fintype I] in
theorem open_space : IsOpen A.space := isOpen_iUnion fun _ => isOpen_ball

omit [LinearOrder I] [Fintype I] in
theorem sub_space : A.core ⊆ A.space := by
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨i,A.cell_region _ hi i (Finset.mem_singleton_self _)⟩

omit [LinearOrder I] [Fintype I] in
theorem cell_core (hs : s.Nonempty) : A.cell s ⊆ A.core := by
  obtain ⟨i,hi⟩ := hs
  exact (A.cell_mono (Finset.singleton_subset_iff.mpr hi)).trans (subset_iUnion (fun j => A.cell {j}) i)

omit [LinearOrder I] [Fintype I] in
theorem nearby (i : I) :
    A.cell {i} ⊆ convexHull ℝ (range A.c ∩ ball (A.c i) (2*A.r)) := by
  refine convexHull_min ?_ (convex_convexHull _ _)
  rintro _ ⟨t,⟨hi,ht,hn⟩,rfl⟩
  obtain ⟨x,hx⟩ := ht
  refine convexHull_mono (𝕜:=ℝ) ?_ (A.node_mem ⟨x,hx⟩ hn).2
  rintro _ ⟨j,hj,rfl⟩
  refine ⟨mem_range_self _,?_⟩
  have he := hx i (hi (Finset.mem_singleton_self _))
  have hg := hx j hj
  rw [mem_ball,two_mul]
  exact (dist_triangle _ x _).trans_lt (add_lt_add
    ((dist_comm _ _).trans_lt hg) he)

end Caps

end Nerve

end Paper
end
