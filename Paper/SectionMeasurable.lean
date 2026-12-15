module

public import Paper.ShiftedSlices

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

/-! ## Measurable parameters for section lifts -/

theorem active_measurable (p : Param B.k) : MeasurableSet (B.active p) := by
  have he : B.active p = B.M ∩ {u | ‖u‖ = 1 ∧ p ∈ G.region u B.split.project} :=
    Subset.antisymm (fun _ h => ⟨h.1,B.unit h.1,h.2⟩) (fun _ h => ⟨h.1,h.2.2⟩)
  rw [he]
  exact B.measurable.inter (fixed_measurable _ _ _)

theorem valid_measurable (p : Param B.k) : MeasurableSet (B.valid p) := by
  by_cases hp : G.inside p.1 p.2.1
  · have he : B.valid p = B.M ∩ {u | ‖u‖ = 1 ∧ p.2.2 ∈
        B.split.project '' face (G.body p.1 p.2.1) u} :=
      Subset.antisymm (fun _ h => ⟨h.1,B.unit h.1,h.2.2⟩) (fun _ h => ⟨h.1,hp,h.2.2⟩)
    rw [he]
    exact B.measurable.inter ((FaceBorel.compact (G.window hp).toSolid
      B.split.project).measurableSet.preimage (measurable_id.prodMk measurable_const))
  simp [valid,hp]

theorem valid_labels (p : Param B.k) :
    MeasurableSet (B.split.slope '' B.valid p) :=
  (B.valid_measurable p).image_of_measurable_injOn B.split.measurable_slope
    (B.injective.mono fun _ hu => hu.1)

open scoped Classical in
def record (u : X) : Param B.k →L[ℝ] X :=
  if hu : u ∈ B.M then (B.axes hu).some.lift else 0

omit [BorelSpace X] in
theorem record_face {p : Param B.k} (hu : u ∈ B.valid p) :
    B.record u p ∈ face (G.body p.1 p.2.1) u ∧ B.split.project (B.record u p) = p.2.2 := by
  rw [record,dite_eq_left hu.1]
  exact ⟨(B.axes hu.1).some.lift_face hu.2.1 hu.2.2,(B.axes hu.1).some.projection _ _ _⟩

omit [BorelSpace X] in
theorem record_agrees {p : Param B.k} (hu : u ∈ B.valid p) {x : X}
    (hx : x ∈ face (G.body p.1 p.2.1) u) (hz : B.split.project x = p.2.2) :
    B.record u p = x :=
  (B.axes hu.1).some.unique hu.2.1 (B.record_face hu).1 hx
    ((B.record_face hu).2.trans hz.symm)

omit [BorelSpace X] in
theorem compact_test {p : Param B.k} (hp : G.inside p.1 p.2.1) {T : Set X} (ht : IsClosed T) :
    IsCompact {u | ‖u‖ = 1 ∧ ∃ x ∈ T, x ∈ face (G.body p.1 p.2.1) u ∧
      B.split.project x = p.2.2} := by
  let S := G.body p.1 p.2.1
  let Y := T ∩ B.split.project ⁻¹' {p.2.2}
  have hY : IsClosed Y := ht.inter (isClosed_singleton.preimage B.split.project.continuous)
  have hd : Solid S := (G.window hp).toSolid
  have he : {u | ‖u‖ = 1 ∧ ∃ x ∈ T, x ∈ face (G.body p.1 p.2.1) u ∧
      B.split.project x = p.2.2} =
      Prod.fst '' ((sphere (0:X) 1 ×ˢ (S ∩ Y)) ∩ {p | p.2 ∈ face S p.1}) := by
    ext u
    constructor
    · rintro ⟨hu,x,hx,he,hz⟩
      exact ⟨(u,x),⟨⟨mem_sphere_zero_iff_norm.mpr hu,he.1,hx,hz⟩,he⟩,rfl⟩
    · rintro ⟨⟨u,x⟩,⟨⟨hu,_,hx,hz⟩,he⟩,rfl⟩
      exact ⟨mem_sphere_zero_iff_norm.mp hu,x,hx,he,hz⟩
  rw [he]
  exact (((isCompact_sphere (0:X) 1).prod (hd.compact.inter_right hY)).inter_right
    (Face.closed_graph hd)).image continuous_fst

end Band

end Coordinate

end Sections
end Paper
end
