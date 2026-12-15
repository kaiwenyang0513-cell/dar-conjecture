module

public import Paper.SliceConversion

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
variable [Nontrivial X]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {π : X →L[ℝ] E} {M V : Set X} {T : Set E}
    {σ ν : Measure X} [IsFiniteMeasure σ] [SigmaFinite ν] {F : X → Measure E}

open FaceGrowth Cells

namespace Piece
open Compound
variable {J : Type*} [Fintype J] [DecidableEq J] {G : Generators K L} {p k m : ℕ}
    {π : X →L[ℝ] EuclideanSpace ℝ (Fin k)}
    {B : X → Family (ℝ × ℝ × EuclideanSpace ℝ (Fin k)) (Fin m) J}
    (h : Piece G M ν π B) (w : X → ℝ≥0∞) (ω : X → Idx (Fin m) p → ℝ)

/-! ## A single choice of section tests works for the entire time interval -/

def output (G : Generators K L) (π : X →L[ℝ] EuclideanSpace ℝ (Fin k))
    (B : X → Family (ℝ × ℝ × EuclideanSpace ℝ (Fin k)) (Fin m) J)
    (w : X → ℝ≥0∞) (ω : X → Idx (Fin m) p → ℝ) (γ t : ℝ) (u : X) :=
  w u * ENNReal.ofReal (innerEnergy G u π (B u) (ω u) γ t)

include h

theorem represent :
    ∃ W : ∀ u : X, Option (SectionTest K L u p),
      ∀ γ t : ℝ, 0 < γ → t ∈ Ico (0:ℝ) 1 →
        AEMeasurable (output G π B w ω γ t) ν →
          (∫⁻ u, portion γ t (W u) ∂common K L (K+L)) =
            ∫⁻ u, output G π B w ω γ t u ∂ν := by
  classical
  let σ := common K L (K+L)
  let Good (u : X) := ∃ D : SectionTest K L u p, ∀ γ t : ℝ, 0 < γ → t ∈ Ico (0:ℝ) 1 →
    portion γ t (some D) = (factor σ M ν u)⁻¹ * output G π B w ω γ t u
  have hg : ∀ᵐ u ∂ν, Good u := by
    filter_upwards [h.charts] with u hu
    obtain ⟨C,hC⟩ := hu
    refine ⟨⟨k,m,C,(factor σ M ν u)⁻¹*w u,ω u⟩,fun γ t hγ ht => ?_⟩
    simp only [portion,output,hC (ω u) hγ ht,mul_assoc]
  let T (u : X) : Option (SectionTest K L u p) :=
    if h : Good u then some h.choose else none
  let W (u : X) : Option (SectionTest K L u p) := if u ∈ M then T u else none
  have hs : σ.restrict M ≪ ν := common_dominates h.left h.right h.sum
  refine ⟨W,fun γ t hγ ht hm => ?_⟩
  have he : (fun u => portion γ t (W u)) = M.indicator (fun u => portion γ t (T u)) := by
    ext u
    by_cases hu : u ∈ M <;> simp [W,hu,portion]
  rw [he,lintegral_indicator h.left.measurable,← change_factor hm hs h.positive]
  apply lintegral_congr_ae
  filter_upwards [hs.ae_le hg] with u hu
  simp only [T,dite_eq_left hu]
  exact hu.choose_spec γ t hγ ht

end Piece

end Sections
end Paper
end
