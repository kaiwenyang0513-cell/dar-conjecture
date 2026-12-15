module

public import Paper.InwardPoints
public import Paper.NerveCarriers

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

namespace Collar
open Metric ConvexVol.Radial
open scoped ContDiff
variable {N : ℕ} [NeZero N] {U : Rotation X N} {x y c : X} {r a b ε : ℝ}
    {S : Set X} {f : X → ℝ}
omit [MeasurableSpace X] [BorelSpace X]

/-! ## A finite invariant family with an interior carrier -/

def Safe (f : X → ℝ) (r : ℝ) (x : X) := 1-r/4 ≤ ‖x‖ ∧ ‖x‖ ≤ 1 ∧ 0 < f x

theorem sheltered (h : Regular f) (ha : 0 < a) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ E : Set X, (∀ y ∈ E, ‖y‖ = 1 ∧ a*r ≤ f y) →
      ∀ c ∈ E, ∀ x ∈ convexHull ℝ (E ∩ ball c (2*r)), Safe f r x := by
  have hs := isCompact_sphere (0:X) 1
  have hn : ∀ x ∈ sphere (0:X) 1, ContDiffAt ℝ 1 (fun y : X => ‖y‖) x :=
    fun _ hx => contDiffAt_id.norm ℝ (norm_ne_zero_iff.mp
      ((mem_sphere_zero_iff_norm.mp hx).trans_ne one_ne_zero))
  filter_upwards [uniform hs (fun _ hx => h.1 _ (mem_sphere_zero_iff_norm.mp hx)) (show 0 < a/4 by positivity),
      uniform hs hn (show (0:ℝ) < 1/8 by norm_num),self_mem_nhdsWithin] with r hf hu hr E he c hc x hx
  have hc' := mem_sphere_zero_iff_norm.mpr (he c hc).1
  have ht := lower_hull (hu c hc') inter_subset_right
    (fun y (hy : y ∈ E ∩ ball c (2*r)) => (he y hy.1).1.ge) hx
  have hq := lower_hull (hf c hc') inter_subset_right
    (fun y (hy : y ∈ E ∩ ball c (2*r)) => (he y hy.1).2) hx
  have hi : E ∩ ball c (2*r) ⊆ closedBall 0 1 := fun y hy => by
    rw [mem_closedBall,dist_zero_right,(he y hy.1).1]
  have hb := convexHull_min hi (convex_closedBall (0:X) 1) hx
  rw [mem_closedBall,dist_zero_right] at hb
  exact ⟨by linarith,hb,by nlinarith [show 0 < r from hr]⟩

omit [FiniteDimensional ℝ X] in
theorem finite_net (U : Rotation X N) (hi : ∀ g x, f (U.move g x) = f x)
    (hs : IsCompact (patch f)) (hd : ∀ x ∈ patch f, Deep f a r x) :
    ∃ E : Set X, E.Finite ∧ (∀ g x, x ∈ E → U.move g x ∈ E) ∧
      (∀ x ∈ E, ‖x‖ = 1 ∧ a*r ≤ f x) ∧
      ∀ y ∈ patch f, ∃ x ∈ E, dist y x < r/2 := by
  let C : Set X := {x | ‖x‖ = 1 ∧ a*r ≤ f x}
  have hu : patch f ⊆ ⋃ x ∈ C, ball x (r/2) := by
    intro y hy
    obtain ⟨x,hx,hh,hb⟩ := hd y hy
    exact mem_iUnion₂.mpr ⟨x,⟨hx,hh⟩,hb⟩
  obtain ⟨A,hA,hfin,hcov⟩ := hs.elim_finite_subcover_image (fun _ _ => isOpen_ball) hu
  refine ⟨⋃ g, U.move g '' A,finite_iUnion fun _ => hfin.image _,?_,?_,?_⟩
  · intro g x hx
    obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨g+i,y,hy,U.add _ _ _⟩
  · intro x hx
    obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp hx
    rw [(U.move i).norm_map,hi]
    exact hA hy
  intro y hy
  obtain ⟨x,hx,hb⟩ := mem_iUnion₂.mp (hcov hy)
  exact ⟨x,mem_iUnion.mpr ⟨0,x,hx,U.zero x⟩,hb⟩

def thick (f : X → ℝ) (r : ℝ) := patch f + closedBall 0 (r/4)

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] in
theorem cover {E : Set X} (hr : 0 < r)
    (hc : ∀ y ∈ patch f, ∃ x ∈ E, dist y x < r/2) :
    thick f r ⊆ ⋃ c : E, ball c.val r := by
  rintro _ ⟨y,hy,z,hz,rfl⟩
  obtain ⟨x,hx,hb⟩ := hc _ hy
  refine mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball.mpr ((dist_triangle _ y _).trans_lt ?_)⟩
  rw [dist_eq_norm,add_sub_cancel_left]
  rw [mem_closedBall,dist_zero_right] at hz
  change ‖z‖ + dist y x < r
  linarith

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] in
theorem thick_mem (hx : x ∈ patch f) (hy : dist y x ≤ r/4) : y ∈ thick f r :=
  ⟨x,hx,y-x,by rwa [mem_closedBall,dist_zero_right,← dist_eq_norm],by dsimp only; rw [add_comm,sub_add_cancel]⟩

omit [FiniteDimensional ℝ X] in
theorem homotopy (h : Regular f) (hr : r < 1) (hx : Safe f r x) :
    x ≠ 0 ∧ ‖x‖⁻¹ • x ∈ patch f ∧
    ∀ t ∈ Icc (0:ℝ) 1, x + t • (‖x‖⁻¹ • x-x) ∈ thick f r := by
  obtain ⟨hx,hb,hf⟩ := hx
  have hn : x ≠ 0 := norm_pos_iff.mp (by linarith)
  have hp : ‖x‖⁻¹ • x ∈ patch f := ⟨unit hn,by rw [h.2.2 _ hn];exact hf.le⟩
  refine ⟨hn,hp,fun _ ht => thick_mem hp ?_⟩
  have hh : dist x (‖x‖⁻¹ • x) ≤ r/4 := by
    rw [distance hn,abs_of_nonpos (sub_nonpos.mpr hb)]
    linarith
  exact (convex_closedBall _ _).add_smul_sub_mem (mem_closedBall.mpr hh)
    (mem_closedBall_self (by linarith [dist_nonneg (x:=x) (y:=‖x‖⁻¹ • x)])) ht

end Collar
end Paper
end
