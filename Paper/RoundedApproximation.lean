module

public import Paper.CombinationLimits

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

open TopologicalSpace
omit [MeasurableSpace X] [BorelSpace X]

/-! ## Passing a common ball summand through approximation and addition -/

structure ApproxRounds (Z : ℕ → Set X) (D : Set X) : Prop where
  body : Rounded D
  bodies : ∀ k, Rounded (Z k)
  common : ∃ r, Padded D r ∧ ∀ k, Padded (Z k) r
  limit : Approaches Z D

namespace ApproxRounds
open Upper
variable {n : ℕ} {Z : ℕ → Set X}

omit [FiniteDimensional ℝ X] in
theorem sum {P : Fin n → Set X} {A : ℕ → Fin n → Set X}
    (h : ∀ i, ApproxRounds (fun k => A k i) (P i)) {c : Fin n → ℝ} (hc : c ∈ weights n) :
    ApproxRounds (fun k => ∑ i, c i • A k i) (∑ i, c i • P i) := by
  obtain ⟨hp,i,hi⟩ := hc
  obtain ⟨r,hr,hp'⟩ := (h i).common
  have hb := pad_sum (fun j => (h j).body) hp hi hr
  have ha (k) := pad_sum (fun j => (h j).bodies k) hp hi (hp' k)
  exact ⟨hb.1,fun k => (ha k).1,⟨_,hb.2,fun k => (ha k).2⟩,
    Approaches.sum (fun j => (h j).limit.scale (c j)) Finset.univ⟩

end ApproxRounds

end Sections
end Paper
end
