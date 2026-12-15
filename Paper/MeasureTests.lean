module

public import Paper.Disintegrate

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

open Area ProbabilityTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {π : X →L[ℝ] E} {M V : Set X} {T : Set E}
    {σ ν : Measure X} [IsFiniteMeasure σ] [SigmaFinite ν] {F : X → Measure E}

/-! ## A common exceptional set for projected conditional measures -/

open MeasurableSpace

theorem countable_pi (B : Type*) [m : MeasurableSpace B] [CountablyGenerated B] :
    ∃ C : Set (Set B), C.Countable ∧ IsPiSystem C ∧ m = generateFrom C := by
  classical
  let A := countableGeneratingSet B
  have hA : A.Countable := countable_countableGeneratingSet
  let : Countable A := hA.to_subtype
  let f (s : Finset A) : Set B := ⋂ i ∈ s, i.val
  have hc : A ⊆ range f := fun t ht => ⟨{⟨t,ht⟩},by ext x; simp only [f,mem_iInter,Finset.mem_singleton,forall_eq]⟩
  refine ⟨range f,countable_range f,?_,?_⟩
  · rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ _
    refine ⟨s ∪ t,?_⟩
    ext x
    simp only [f,mem_iInter,Finset.mem_union,mem_inter_iff]
    grind
  · refine le_antisymm ?_ (generateFrom_le ?_)
    · exact (generateFrom_countableGeneratingSet (α:=B)).symm.le.trans (generateFrom_mono hc)
    · rintro _ ⟨s,rfl⟩
      exact MeasurableSet.biInter s.countable_toSet fun i _ =>
        measurableSet_countableGeneratingSet i.property

theorem ae_measure_eq {A B : Type*} [MeasurableSpace A] [m : MeasurableSpace B]
    [CountablyGenerated B] {μ : Measure A} {F G : A → Measure B}
    (hf : ∀ᵐ a ∂μ, IsFiniteMeasure (F a))
    (he : ∀ T : Set B, MeasurableSet T → ∀ᵐ a ∂μ, F a T = G a T) :
    ∀ᵐ a ∂μ, F a = G a := by
  obtain ⟨C,hc,hp,hm⟩ := countable_pi B
  have h₁ : ∀ᵐ a ∂μ, ∀ t ∈ C, F a t = G a t := by
    rw [ae_ball_iff hc]
    intro t ht
    exact he t (by rw [hm]; exact measurableSet_generateFrom ht)
  filter_upwards [hf, h₁, he univ MeasurableSet.univ] with a ha h₁ h₂
  exact ext_of_generate_finite C hm hp h₁ h₂

end Sections
end Paper
end
