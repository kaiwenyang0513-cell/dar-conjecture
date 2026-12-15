module

public import Paper.AxialCoordinates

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

namespace Axes
variable (C : Axes G u π)

/-! ## Linear lift on the closed faces, including the relative boundary -/

omit [FiniteDimensional ℝ X]
section
omit [FiniteDimensional ℝ E]

theorem recover (h : G.inside a b) (hx : x ∈ face (G.body a b) u) :
    C.lift (a,b,π x) = x := by
  let x₀ := (a+G.η*b) • C.x₀ + (b+G.η*a) • C.y₀
  have hy : x₀ ∈ face (G.body a b) u := by
    rw [G.exposed h]
    exact add_mem_add (smul_mem_smul_set C.first) (smul_mem_smul_set C.second)
  have hh := C.left (x-x₀) (by rw [← G.common h]; exact DirectionsLemma.sub_mem hx hy)
  dsimp only [x₀] at hh
  simp only [map_sub,map_add,map_smul] at hh
  rw [formula,offset,offset]
  have hz := sub_eq_iff_eq_add.mp hh
  rw [hz]
  module

theorem lift_face {z : E} (h : G.inside a b) (hz : z ∈ π '' face (G.body a b) u) :
    C.lift (a,b,z) ∈ face (G.body a b) u := by
  obtain ⟨x,hx,rfl⟩ := hz
  rwa [C.recover h hx]

include C in
theorem unique (h : G.inside a b) : InjOn π (face (G.body a b) u) := by
  intro x hx y hy he
  exact (C.recover h hx).symm.trans ((congrArg (fun z => C.lift (a,b,z)) he).trans
    (C.recover h hy))

end

include C in
theorem solid (h : G.inside a b) : Solid (π '' face (G.body a b) u) := by
  apply projected_solid (G.window h).toSolid
  exact fun z => ⟨C.inverse z,by rw [G.common h]; exact C.range z,C.right z⟩

include C in
theorem originals : Solid (π '' face K u) ∧ Solid (π '' face L u) := by
  constructor
  · have h := C.solid (G.positive zero_le_one le_rfl (by norm_num))
    rwa [G.first_body] at h
  · have h := C.solid (G.positive le_rfl zero_le_one (by norm_num))
    rwa [G.second_body] at h

end Axes

end Generators

end Sections
end Paper
end
