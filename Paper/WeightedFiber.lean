module

public import Paper.FiberMean

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Chords
open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {U : Set E} {x y z v : E} {f g : E → ℝ≥0∞} {s t δ : ℝ}

open Sweep Compound Matrix
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [Nontrivial Y] [MeasurableSpace Y] [BorelSpace Y] {K L : Set Y} {T : ℝ}
    {J : Type*} [LinearOrder J] [Fintype J] {e : OrthonormalBasis J ℝ Y} {p : ℕ}
    {β : Y → Idx J p → ℝ} {k : ℕ → ℕ} {W : Y → ℝ≥0∞} {F : E → Y}

/-! ## Removing the positive area density on compact subsets of a fiber -/

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] [μ.IsAddHaarMeasure] in
theorem unweight {ρ : E → ℝ} (hc : ContinuousOn ρ U) (hp : ∀ x ∈ U, 0 < ρ x)
    (hi : (∫⁻ z in U, ENNReal.ofReal (ρ z) * f z ∂μ) ≠ ⊤) (S : Set E)
    (hs : IsCompact S) (hu : S ⊆ U) : (∫⁻ z in S, f z ∂μ) ≠ ⊤ := by
  rcases S.eq_empty_or_nonempty with he|he
  · simp [he]
  obtain ⟨x,hx,hmin⟩ := hs.exists_isMinOn he (hc.mono hu)
  have hb : ENNReal.ofReal (ρ x) * (∫⁻ z in S, f z ∂μ) < ⊤ := by
    rw [← lintegral_const_mul' _ f ENNReal.ofReal_ne_top]
    refine lt_of_le_of_lt ?_ (lt_top_iff_ne_top.mpr hi)
    exact (setLIntegral_mono' hs.measurableSet fun z hz =>
      mul_le_mul_left (ENNReal.ofReal_le_ofReal (hmin hz)) _).trans (lintegral_mono_set hu)
  intro he'
  rw [he',ENNReal.mul_top (ENNReal.ofReal_pos.mpr (hp x (hu hx))).ne'] at hb
  exact lt_irrefl _ hb

theorem Fiber.select (h : Fiber K L T U F) (H : Estimates e K L T β k W)
    (hF : Measurable F) (hf : μ U ≠ ⊤) {ρ : E → ℝ} (hc : ContinuousOn ρ U)
    (hp : ∀ z ∈ U, 0 < ρ z)
    (hi : (∫⁻ z in U, ENNReal.ofReal (ρ z) * W (F z) ∂μ) ≠ ⊤) :
    ∀ᵐ z ∂μ.restrict U,
      tensor e K L p (F z) *ᵥ mean μ U (Sweep.sharp e K L β ∘ F) = β (F z) := by
  by_cases hz : μ U = 0
  · simp [Measure.restrict_eq_zero.mpr hz]
  obtain ⟨b,hb⟩ := h.constant H hF (unweight hc hp hi)
  rw [mean_eq hz hf (b:=Sweep.sharp e K L β ∘ F) (v:=b) (hb.mono fun z hz' => hz'.1)]
  exact hb.mono fun _ h' => h'.2

end Chords
end Paper
end
