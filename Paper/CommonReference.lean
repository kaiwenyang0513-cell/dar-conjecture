module

public import Paper.ProjectedLaw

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

/-! ## The same conversion factor for all three projected laws -/

def factor (σ : Measure X) (M : Set X) (ν : Measure X) : X → ℝ≥0∞ :=
  (σ.restrict M).rnDeriv ν

omit [FiniteDimensional ℝ E] in
theorem Presents.test (h : Presents M ν π D F)
    (hd : marginal D ≪ σ) (hs : σ.restrict M ≪ ν) (ht : MeasurableSet T) :
    ∀ᵐ u ∂ν, (factor σ M ν u • (fiber σ D u).map π) T = F u T := by
  simp only [Measure.smul_apply,smul_eq_mul,factor]
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀
    ((Measure.measurable_rnDeriv _ _).mul (fiber_meas D ht)).aemeasurable (h.tests _ ht) ?_
  intro V hv _
  rw [setLIntegral_rnDeriv_mul hs (fiber_meas D ht).aemeasurable hv,
    Measure.restrict_restrict hv,fiber_formula hd (hv.inter h.measurable) ht,h.area V hv T ht]

theorem Presents.fibers (h : Presents M ν π D F)
    (hd : marginal D ≪ σ) (hs : σ.restrict M ≪ ν) :
    ∀ᵐ u ∂ν, factor σ M ν u • (fiber σ D u).map π = F u := by
  apply ae_measure_eq
  · filter_upwards [Measure.rnDeriv_lt_top (σ.restrict M) ν] with u hu
    exact Measure.smul_finite _ hu.ne
  · exact fun _ ht => h.test hd hs ht

variable {G H : X → Measure E}

omit [FiniteDimensional ℝ E] [BorelSpace E] [SigmaFinite ν] in
theorem common_dominates (h₁ : Presents M ν π K F) (h₂ : Presents M ν π L G)
    (h₃ : Presents M ν π (K+L) H) : (common K L (K+L)).restrict M ≪ ν := by
  rw [common,Measure.restrict_add,Measure.restrict_add]
  intro V hv
  simp only [Measure.add_apply,h₁.dominates hv,h₂.dominates hv,h₃.dominates hv,add_zero]

theorem three_laws (h₁ : Presents M ν π K F) (h₂ : Presents M ν π L G)
    (h₃ : Presents M ν π (K+L) H) :
    let σ := common K L (K+L)
    ∀ᵐ u ∂ν, factor σ M ν u • (fiber σ K u).map π = F u ∧
      factor σ M ν u • (fiber σ L u).map π = G u ∧
      factor σ M ν u • (fiber σ (K+L) u).map π = H u := by
  obtain ⟨hK,hL,hD⟩ := dominate K L (K+L)
  have hs := common_dominates h₁ h₂ h₃
  exact (h₁.fibers hK hs).and ((h₂.fibers hL hs).and (h₃.fibers hD hs))

end Sections
end Paper
end
