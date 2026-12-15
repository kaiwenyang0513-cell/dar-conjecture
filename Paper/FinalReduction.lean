module

public import Paper.EndpointLimit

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

/-! ## The final contradiction from the two section estimates

The reductions in `Paper.AngularReduction` and `Paper.ContactLemma` pass
these estimates to normal forms. The proof of `dar_B` in
`Paper.WeightedInequality` supplies both estimates for the same form. -/

open FaceGrowth

theorem B_of_limits
    (limits : ∀ (m N : ℕ) [NeZero N] [Nontrivial (Rn m)] (U : Rotation (Rn m) N)
      (s : ℝ) (P Q : Set (Rn m)), Extremal U s P Q →
      ∀ (γ ε : ℝ) (R : Set (Rn m)), Admissible U P Q R s γ ε →
        ∃ p : ℕ, p < m-1 ∧ ∀ᶠ T in 𝓝[>] (0:ℝ),
          LimitInequalities (primeLeft P R s ε) (secondBody Q R ε) p γ T) :
    TheoremB := by
  by_contra hB
  obtain ⟨s,m,N,hN,U,P,Q,H,_⟩ := proposition_2_1 hB
  let : Nontrivial (Rn m) := Module.nontrivial_of_finrank_pos
    ((by decide : 0 < 3).trans_le H.dim)
  obtain ⟨γ,hγ⟩ := H.perturbations
  obtain ⟨ε,R,ha⟩ := hγ.exists
  obtain ⟨p,hp,ht⟩ := limits m N U s P Q H γ ε R ha
  have hp' : p < Module.finrank ℝ (Rn m)-1 := by simpa only [Rn,finrank_euclideanSpace_fin] using hp
  obtain ⟨T,h₁,h₂⟩ := ((exclude_limits H ha hp').and ht).exists
  exact h₁ h₂

end Paper
end
