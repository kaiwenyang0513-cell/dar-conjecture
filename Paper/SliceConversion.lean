module

public import Paper.MarkedSection
public import Paper.NormalSum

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
variable {I J : Type*} [LinearOrder I] [Fintype I] [Fintype J] [DecidableEq J]
    {G : Generators K L} {B : Family (ℝ × ℝ × E) I J}

/-! ## Returning integrals over a section piece to the common normal measure -/

omit [BorelSpace X] [Nontrivial X] in
theorem change_factor {g : X → ℝ≥0∞} (hg : AEMeasurable g ν)
    (hm : σ.restrict M ≪ ν) (hc : ∀ᵐ u ∂ν, factor σ M ν u ≠ 0) :
    (∫⁻ u in M, (factor σ M ν u)⁻¹*g u ∂σ) = ∫⁻ u, g u ∂ν := by
  have h' : AEMeasurable (fun u => (factor σ M ν u)⁻¹*g u) ν :=
    (Measure.measurable_rnDeriv _ _).inv.aemeasurable.mul hg
  rw [← lintegral_rnDeriv_mul hm h']
  apply lintegral_congr_ae
  filter_upwards [hc,Measure.rnDeriv_lt_top (σ.restrict M) ν] with u hu ht
  unfold factor at hu ⊢
  rw [← mul_assoc,ENNReal.mul_inv_cancel hu ht.ne,one_mul]

def innerEnergy (G : Generators K L) (u : X) (π : X →L[ℝ] E) (B : Family (ℝ × ℝ × E) I J)
    {p : ℕ} (ω : Compound.Idx I p → ℝ) (γ t : ℝ) : ℝ :=
  FaceGrowth.mass volume (Generators.Axes.contact G u π (γ*(1-t)) t)
    (SectionData.weighted B.mass B.hessian ω) (γ*(1-t)) t

namespace Piece
variable {B₀ : X → Family (ℝ × ℝ × E) I J} (h : Piece G M ν π B₀)
include h

theorem charts :
    let σ := common K L (K+L)
    ∀ᵐ u ∂ν, ∃ C : Chart E I L (fiber σ K u) (fiber σ L u) (fiber σ (K+L) u),
      ∀ {p : ℕ} (ω : Compound.Idx I p → ℝ) {γ t : ℝ}, 0 < γ → t ∈ Ico (0:ℝ) 1 →
        C.integral γ t ω = innerEnergy G u π (B₀ u) ω γ t := by
  filter_upwards [three_laws h.left h.right h.sum,h.good,h.positions] with u he hg hf
  obtain ⟨h₁,h₂,h₃⟩ := he
  obtain ⟨⟨C⟩,hC⟩ := hg
  refine ⟨C.chart h.lengths hC hf h₁ h₂ h₃,?_⟩
  intro p ω γ t hγ ht
  change FaceGrowth.mass volume (moving C.lift L (interior (π '' face K u))
    (interior (π '' face L u)) γ t) _ _ _ = _
  rw [C.mark hγ ht]
  rfl

end Piece

end Sections
end Paper
end
