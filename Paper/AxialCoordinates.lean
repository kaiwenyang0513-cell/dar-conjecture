module

public import Paper.ProjectedInteriors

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

/-! ## Linear coordinates adapted to a face direction -/

structure Axes (G : Generators K L) (u : X) (π : X →L[ℝ] E) where
  inverse : E →L[ℝ] X
  range : ∀ e, inverse e ∈ G.space u
  left : ∀ v ∈ G.space u, inverse (π v) = v
  right : ∀ e, π (inverse e) = e
  x₀ : X
  y₀ : X
  first : x₀ ∈ face G.A u
  second : y₀ ∈ face G.B u

omit [FiniteDimensional ℝ X] in
theorem axes_of_bijective (h : Function.Bijective
    (π.toLinearMap.domRestrict (G.space u))) : Nonempty (Axes G u π) := by
  let e := LinearEquiv.ofBijective (π.toLinearMap.domRestrict (G.space u)) h
  let f := (G.space u).subtype.comp e.symm.toLinearMap
  obtain ⟨x,hx,he⟩ := G.left.attains u
  obtain ⟨y,hy,hf⟩ := G.right.attains u
  refine ⟨⟨f.toContinuousLinearMap,fun z => (e.symm z).property,?_,?_,x,y,⟨hx,he⟩,⟨hy,hf⟩⟩⟩
  · exact fun v hv => congrArg Subtype.val (e.symm_apply_apply (⟨v,hv⟩ : G.space u))
  · exact e.apply_symm_apply

namespace Axes
variable (C : Axes G u π)

def offset (π : X →L[ℝ] E) (T : E →L[ℝ] X) (v : X) := v-T (π v)

def lift : (ℝ × ℝ × E) →L[ℝ] X :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × E)).smulRight (offset π C.inverse C.x₀ +
    G.η • offset π C.inverse C.y₀) +
  ((ContinuousLinearMap.fst ℝ ℝ E).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × E))).smulRight
    (offset π C.inverse C.y₀ + G.η • offset π C.inverse C.x₀) +
  C.inverse.comp ((ContinuousLinearMap.snd ℝ ℝ E).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × E)))

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ E] in
theorem formula (a b : ℝ) (z : E) :
    C.lift (a,b,z) = (a+G.η*b) • offset π C.inverse C.x₀ +
      (b+G.η*a) • offset π C.inverse C.y₀ + C.inverse z := by
  change a • (offset π C.inverse C.x₀ + G.η • offset π C.inverse C.y₀) +
    b • (offset π C.inverse C.y₀ + G.η • offset π C.inverse C.x₀) + C.inverse z = _
  module

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ E] in
theorem projection (a b : ℝ) (z : E) : π (C.lift (a,b,z)) = z := by
  rw [formula]
  simp only [map_add,map_smul,offset,map_sub,C.right,sub_self,smul_zero,zero_add]

end Axes

end Generators

end Sections
end Paper
end
