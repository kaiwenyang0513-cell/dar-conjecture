module

public import Paper.OrdinaryEquality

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

/-! ## Theorem C, after Theorem B -/

theorem weighted_of_B (H : TheoremB) : WeightedEquality := by
  intro n hn K L hk hl
  let : NeZero n := ⟨hn.ne'⟩
  have hd : Module.finrank ℝ (Rn n) ≠ 0 := Module.finrank_pos.ne'
  have he := Equality.weighted_necessary H hk.window hl.window
  have hr := fun h : Model false K L => h.weighted volume hd hk.window hl.window
  rw [finrank_euclideanSpace_fin] at he hr
  exact ⟨he,hr⟩

theorem ordinary_of_B (H : TheoremB) : OrdinaryEquality := by
  intro n hn K L hk hl
  let : NeZero n := ⟨hn.ne'⟩
  have he := Equality.ordinary_necessary H hk.solid hl.solid
  have hr := Equality.ordinary_sufficient hk.solid hl.solid
  rw [finrank_euclideanSpace_fin] at he hr
  exact ⟨⟨fun h => he (.inl h),fun h => (hr h).1⟩,
    ⟨fun h => he (.inr h),fun h => (hr h).2.1⟩⟩

theorem C_of_B (H : TheoremB) : TheoremC := ⟨weighted_of_B H,ordinary_of_B H⟩

end Paper
end
