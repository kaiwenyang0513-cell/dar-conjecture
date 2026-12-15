module

public import Paper.FreeCover
public import Paper.MixedCover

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

/-! ## A point of intersection inside the convex hull of the centers -/

omit [Fintype I] [LinearOrder I] [FiniteDimensional ℝ X]

def vertices (s : Finset I) := A.c '' (s : Set I)

omit [Nonempty I] in
theorem nearest_bound {x y z : X} (h : ⟪x-y,z-y⟫ ≤ 0) :
    dist y z ≤ dist x z := by
  rw [dist_comm y,dist_eq_norm,dist_eq_norm,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hh := norm_sub_sq_real (x-y) (z-y)
  rw [sub_sub_sub_cancel_right] at hh
  linarith [sq_nonneg ‖x-y‖]

omit [Nonempty I] in
theorem convex_region (s : Finset I) : Convex ℝ (A.region s) := by
  intro x hx y hy a b ha hb he i hi
  exact (convex_ball _ _ : Convex ℝ (ball (A.c i) A.r)) (hx i hi) (hy i hi) ha hb he

theorem meet_hull (hs : s ∈ A.complex.faces) (hn : s.Nonempty) :
    ∃ z ∈ A.region s, z ∈ convexHull ℝ (A.vertices s) := by
  obtain ⟨x,hx⟩ := hs
  have hc : IsCompact (convexHull ℝ (A.vertices s)) :=
    (s.finite_toSet.image A.c).isCompact_convexHull ℝ
  have hv := convex_convexHull ℝ (A.vertices s)
  obtain ⟨i,hi⟩ := hn
  have ht (j) (hj : j ∈ s) : A.c j ∈ convexHull ℝ (A.vertices s) :=
    subset_convexHull ℝ _ (mem_image_of_mem _ hj)
  obtain ⟨z,hz,he⟩ := exists_norm_eq_iInf_of_complete_convex ⟨_,ht i hi⟩ hc.isComplete hv x
  refine ⟨z,fun j hj => ?_,hz⟩
  exact (nearest_bound ((norm_eq_iInf_iff_real_inner_le_zero hv hz).mp he _ (ht j hj))).trans_lt
    (hx j hj)

open scoped Classical

def node (s : Finset I) : X :=
  if h : s ∈ A.complex.faces ∧ s.Nonempty then (A.meet_hull h.1 h.2).choose else 0

theorem node_mem (hs : s ∈ A.complex.faces) (hn : s.Nonempty) :
    A.node s ∈ A.region s ∧ A.node s ∈ convexHull ℝ (A.vertices s) := by
  rw [node,dite_eq_left (And.intro hs hn)]
  exact (A.meet_hull hs hn).choose_spec

end Caps

end Nerve

end Paper
end
