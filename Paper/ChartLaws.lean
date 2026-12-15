module

public import Paper.ChartOfSections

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

/-! ## Converting a piece described in section coordinates to conditional laws -/

def chartLaw (G : Generators K L) (π : X →L[ℝ] E)
    (P : X → Family (ℝ × ℝ × E) I J) (a b : ℝ) (u : X) :=
  distribution G u π (P u) a b

structure Piece (G : Generators K L) (M : Set X) (ν : Measure X)
    (π : X →L[ℝ] E) (P : X → Family (ℝ × ℝ × E) I J) : Prop where
  lengths : Fintype.card I + Module.finrank ℝ E = Module.finrank ℝ X - 1
  left : Presents M ν π K (chartLaw G π P 1 0)
  right : Presents M ν π L (chartLaw G π P 0 1)
  sum : Presents M ν π (K+L) (chartLaw G π P 1 1)
  good : ∀ᵐ u ∂ν, Nonempty (G.Axes u π) ∧
    Data (G.region u π) (P u).mass (P u).hessian

namespace Piece
variable {B₀ : X → Family (ℝ × ℝ × E) I J} (h : Piece G M ν π B₀)
include h

theorem positive :
    ∀ᵐ u ∂ν, factor (common K L (K+L)) M ν u ≠ 0 := by
  filter_upwards [three_laws h.left h.right h.sum, h.good] with u he hg
  obtain ⟨h₁,_⟩ := he
  obtain ⟨⟨C⟩,hd⟩ := hg
  intro hz
  rw [hz,zero_smul,chartLaw,distribution,G.first_closed] at h₁
  exact (C.inputs.first hd).law_ne volume h₁.symm

theorem reverse : ν ≪ (common K L (K+L)).restrict M := by
  have hs := common_dominates h.left h.right h.sum
  let σ := (common K L (K+L)).restrict M
  have hf : ν ≪ ν.withDensity (σ.rnDeriv ν) := by
    intro T h₀
    have ha := (withDensity_apply_eq_zero (Measure.measurable_rnDeriv σ ν)).mp h₀
    refine (measure_congr ?_).trans ha
    filter_upwards [h.positive] with u hu
    exact propext ⟨fun ht => ⟨hu,ht⟩,fun ht => ht.2⟩
  rwa [Measure.withDensity_rnDeriv_eq _ _ hs] at hf

theorem positions : ∀ᵐ u ∂ν, ∀ᵐ x ∂fiber (common K L (K+L)) K u, x ∈ face K u := by
  have hk : Window K := by
    have hh := G.window (G.positive zero_le_one le_rfl (by norm_num))
    rwa [G.first_body] at hh
  exact h.reverse.ae_le (ae_restrict_of_ae (Area.on_face hk (dominate K L (K+L)).1))

end Piece

end Sections
end Paper
end
