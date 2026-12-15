module

public import Paper.ContactCohomology
public import Paper.AngularReduction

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

open Sections Sections.Coordinate
variable {N : ℕ} [NeZero N] {U : Rotation X N} {P Q R : Set X} {s γ ε : ℝ}

/-! ## Lemma 4.1 and the choice of degree for the normal energy estimates -/

theorem Admissible.period (h : Admissible U P Q R s γ ε) (H : Extremal U s P Q) :
    ∃ p < d-1, Collar.Cohomology (firstBody P R s γ ε) (secondBody Q R ε) p := by
  let : Nontrivial X := Module.nontrivial_of_finrank_pos ((by decide : 0 < 3).trans_le H.dim)
  obtain ⟨hk,hl⟩ := (h.bodies H).windows
  obtain ⟨ha,hb⟩ := h.padded H
  obtain ⟨hn,hm⟩ := h.signs H
  exact Collar.cohomology ((by decide : 1 < 3).trans_le H.dim)
    (h.bodies H) hk hl ha hb h.transverse hn hm

theorem lemma_4_1 [Nontrivial X] (H : Extremal U s P Q) :
    ∃ γ : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ R, Admissible U P Q R s γ ε ∧
      (∃ p < d-1, Collar.Cohomology (firstBody P R s γ ε) (secondBody Q R ε) p) ∧
      ∀ x ∈ closure (Contact (firstBody P R s γ ε) (secondBody Q R ε)),
        0 < gap (firstBody P R s γ ε) (secondBody Q R ε) (Gauge.normal (firstBody P R s γ ε) x) := by
  obtain ⟨γ,hγ⟩ := H.perturbations
  refine ⟨γ,?_⟩
  filter_upwards [hγ] with ε he
  obtain ⟨R,h⟩ := he
  exact ⟨R,h,h.period H,fun _ hx => h.gap_positive H hx⟩

theorem B_of_closed_forms
    (bounds : ∀ (m N : ℕ) [NeZero N] [Nontrivial (Rn m)] (U : Rotation (Rn m) N)
      (s : ℝ) (P Q : Set (Rn m)), Extremal U s P Q →
      ∀ (γ ε : ℝ) (R : Set (Rn m)), Admissible U P Q R s γ ε →
        ∀ p : ℕ, p < m-1 → Collar.Cohomology (firstBody P R s γ ε) (secondBody Q R ε) p →
          ∀ᶠ T in 𝓝[>] (0:ℝ), NormalBounds (EuclideanSpace.basisFun (Fin m) ℝ)
            (primeLeft P R s ε) (secondBody Q R ε) p γ T) :
    TheoremB := by
  apply B_of_normal_bounds
  intro m N _ _ U s P Q H γ ε R h
  obtain ⟨p,hp,hc⟩ := h.period H
  have hp' : p < m-1 := by simpa [Rn] using hp
  exact ⟨p,hp',bounds m N U s P Q H γ ε R h p hp' hc⟩

end Paper
end
