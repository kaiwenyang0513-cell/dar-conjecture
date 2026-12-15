module

public import Paper.CosineProjection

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

/-! ## Removing a positive cosine weight from a rectangle identity -/

theorem remove_cosine {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    {σ : Measure (Z × W)} {ν : Measure Z} {f c : Z → ℝ≥0∞}
    {M V : Set Z} {T : Set W} (hm : MeasurableSet M) (ht : MeasurableSet T)
    (hf : Measurable f) (hc : Measurable c) (hp : ∀ z ∈ M, c z ≠ 0 ∧ c z ≠ ∞)
    (h : ∀ A, MeasurableSet A →
      (σ.withDensity (fun p => c p.1)) ((A ∩ M) ×ˢ T) = ∫⁻ z in A, f z ∂ν)
    (hv : MeasurableSet V) :
    σ ((V ∩ M) ×ˢ T) = ∫⁻ z in V, f z ∂ν.withDensity (fun z => (c z)⁻¹) := by
  let η := σ.withDensity (fun p => c p.1)
  have he (A : Set Z) : Prod.fst ⁻¹' A ∩ M ×ˢ T = (A ∩ M) ×ˢ T := by
    ext p
    exact and_assoc.symm
  have ha : (η.restrict (M ×ˢ T)).map Prod.fst = ν.withDensity f := by
    ext A hA
    rw [Measure.map_apply measurable_fst hA,Measure.restrict_apply (measurable_fst hA),
      he,withDensity_apply _ hA]
    exact h A hA
  have hl : ∀ᵐ p ∂σ.restrict ((V ∩ M) ×ˢ T), (c p.1) * (c p.1)⁻¹ = 1 := by
    filter_upwards [ae_restrict_mem ((hv.inter hm).prod ht)] with p hp'
    exact ENNReal.mul_inv_cancel (hp _ hp'.1.2).1 (hp _ hp'.1.2).2
  have hi : Measurable (fun z => (c z)⁻¹) := hc.inv
  rw [setLIntegral_withDensity_eq_setLIntegral_mul ν hi hf hv,mul_comm,
    ← setLIntegral_withDensity_eq_setLIntegral_mul ν hf hi hv,← ha,
    setLIntegral_map hv hi measurable_fst,Measure.restrict_restrict (measurable_fst hv),
    he]
  unfold η
  rw [setLIntegral_withDensity_eq_setLIntegral_mul σ
    (show Measurable (fun p : Z × W => c p.1) from hc.comp measurable_fst)
    (show Measurable (fun p : Z × W => (c p.1)⁻¹) from hi.comp measurable_fst)
    ((hv.inter hm).prod ht)]
  exact (lintegral_congr_ae (g:=fun _ => 1) hl).trans (by simp) |>.symm

end Sections
end Paper
end
