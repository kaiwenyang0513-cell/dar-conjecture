module

public import Paper.ProjectedSector
public import Paper.ProjectedData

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

open DirectionsLemma
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Generators K L} {π : X →L[ℝ] E} {F H : Set E}

omit [MeasurableSpace X] [BorelSpace X]

namespace Generators

/-! ## The section domains and the two input faces of §6 -/

open FaceGrowth

omit [FiniteDimensional ℝ X]
section
omit [FiniteDimensional ℝ E]

variable (G u π)

theorem scale_mem {p : ℝ × ℝ × E} (hp : p ∈ G.region u π) (hr : 0 < r) :
    r • p ∈ G.region u π := by
  refine ⟨G.inside_smul hp.1 hr,?_⟩
  change r • p.2.2 ∈ interior (G.closedFace u π (r*p.1) (r*p.2.1))
  rw [G.scale u π hp.1 hr,interior_smul₀ hr.ne']
  exact smul_mem_smul_set hp.2

theorem add_mem {p q : ℝ × ℝ × E} (hp : p ∈ G.region u π) (hq : q ∈ G.region u π) :
    p+q ∈ G.region u π := by
  refine ⟨G.inside_add hp.1 hq.1,?_⟩
  change p.2.2+q.2.2 ∈ interior (G.closedFace u π (p.1+q.1) (p.2.1+q.2.1))
  rw [G.sum u π hp.1 hq.1]
  exact interior_sum hp.2 (interior_subset hq.2)

theorem cone : SectionData.Cone (G.region u π) := by
  refine ⟨G.isOpen u π,?_,fun _ hp _ hr => G.scale_mem u π hp hr⟩
  intro p hp q hq a b ha hb he
  rcases ha.eq_or_lt with h₀|ha
  · subst a; simp at he; simpa [he] using hq
  rcases hb.eq_or_lt with h₀|hb
  · subst b; simp at he; simpa [he] using hp
  exact G.add_mem u π (G.scale_mem u π hp ha) (G.scale_mem u π hq hb)

theorem first_closed : G.closedFace u π 1 0 = π '' face K u := by rw [closedFace,G.first_body]

theorem second_closed : G.closedFace u π 0 1 = π '' face L u := by rw [closedFace,G.second_body]

theorem total_closed : G.closedFace u π 1 1 = π '' face K u + π '' face L u := by
  have h := G.sum u π (G.positive zero_le_one le_rfl (by norm_num))
    (G.positive le_rfl zero_le_one (by norm_num))
  simpa only [add_zero,zero_add,first_closed,second_closed] using h

end

namespace Axes
variable (C : Axes G u π)
include C

theorem total_open : interior (G.closedFace u π 1 1) =
    interior (π '' face K u) + interior (π '' face L u) := by
  obtain ⟨hk,hl⟩ := C.originals
  rw [G.total_closed,interior_total hk.convex hl.convex hk.full hl.full]

theorem inputs : Faces (G.region u π) (interior (π '' face K u)) (interior (π '' face L u)) := by
  obtain ⟨hk,hl⟩ := C.originals
  refine ⟨isOpen_interior,isOpen_interior,hk.convex.interior,hl.convex.interior,
    hk.compact.isBounded.subset interior_subset,hl.compact.isBounded.subset interior_subset,
    hk.full,hl.full,fun z hz => ⟨G.positive zero_le_one le_rfl (by norm_num [FaceGrowth.point]),?_⟩,
    fun z hz => ⟨G.positive le_rfl zero_le_one (by norm_num [FaceGrowth.point]),?_⟩⟩
  · change z ∈ interior (G.closedFace u π 1 0)
    rwa [G.first_closed]
  · change z ∈ interior (G.closedFace u π 0 1)
    rwa [G.second_closed]
end Axes

end Generators

end Sections
end Paper
end
