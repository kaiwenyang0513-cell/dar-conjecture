module

public import Paper.MeasureTests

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

/-! ## Replacing the reference measure on one Borel piece of normals -/

structure Presents (M : Set X) (ν : Measure X) (π : X →L[ℝ] E) (D : Set X)
    (F : X → Measure E) : Prop where
  measurable : MeasurableSet M
  tests : ∀ T, MeasurableSet T → AEMeasurable (fun u => F u T) ν
  area : ∀ V, MeasurableSet V → ∀ T, MeasurableSet T →
    (law D) ((V ∩ M) ×ˢ (π ⁻¹' T)) = ∫⁻ u in V, F u T ∂ν

omit [FiniteDimensional ℝ E] [IsFiniteMeasure σ] in
theorem fiber_meas (D : Set X) (hT : MeasurableSet T) :
    Measurable (fun u => (fiber σ D u).map π T) := by
  simp only [Measure.map_apply π.continuous.measurable hT,fiber,Measure.smul_apply,smul_eq_mul]
  exact (Measure.measurable_rnDeriv _ _).ennreal_toReal.ennreal_ofReal.mul
    ((law D).condKernel.measurable_coe (hT.preimage π.continuous.measurable))

omit [FiniteDimensional ℝ E] in
theorem fiber_formula (hd : marginal D ≪ σ) (hv : MeasurableSet V) (hT : MeasurableSet T) :
    (∫⁻ u in V, (fiber σ D u).map π T ∂σ) = law D (V ×ˢ (π ⁻¹' T)) := by
  have hm := hT.preimage π.continuous.measurable
  calc
    _ = ∫⁻ u in V, (marginal D).rnDeriv σ u * (law D).condKernel u (π ⁻¹' T) ∂σ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae (Measure.rnDeriv_lt_top (marginal D) σ)] with u hu
      rw [Measure.map_apply π.continuous.measurable hT,fiber,Measure.smul_apply,smul_eq_mul,
        ENNReal.ofReal_toReal hu.ne]
    _ = _ := by
      rw [setLIntegral_rnDeriv_mul hd ((law D).condKernel.measurable_coe hm).aemeasurable hv,
        marginal,← Measure.compProd_apply_prod hv hm,Measure.disintegrate]

namespace Presents
variable (h : Presents M ν π D F)
include h

omit [FiniteDimensional ℝ E] [BorelSpace E] [SigmaFinite ν] in
theorem dominates : (marginal D).restrict M ≪ ν := by
  apply Measure.AbsolutelyContinuous.mk
  intro V hv hz
  have he := h.area V hv univ MeasurableSet.univ
  rw [Measure.restrict_apply hv,marginal,Measure.fst_apply (hv.inter h.measurable)]
  rw [preimage_univ,Measure.restrict_eq_zero.mpr hz,lintegral_zero_measure] at he
  rw [show (Prod.fst : X × X → X) ⁻¹' (V ∩ M) = (V ∩ M) ×ˢ univ by ext; simp]
  exact he

end Presents

end Sections
end Paper
end
