module

public import Paper.Disintegrate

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

open ConvexVol.Radial Metric SupportSets CutFamily

/-! ## Passage from continuous normal weights to an almost-everywhere inequality -/

namespace Area

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [μ.IsAddHaarMeasure]
theorem closed_limit {f : X → ℝ} (hf : Integrable f μ) {C : Set X} (hc : IsClosed C)
    {w : ℕ → X → ℝ} (hw : ∀ n, Continuous (w n))
    (hb : ∀ n x, w n x ∈ Icc (0:ℝ) 1)
    (ht : ∀ x, (fun n => w n x) =ᶠ[atTop] (fun _ => C.indicator (fun _ => (1:ℝ)) x)) :
    Tendsto (fun n => ∫ x, w n x * f x ∂μ) atTop (𝓝 (∫ x in C, f x ∂μ)) := by
  rw [← integral_indicator hc.measurableSet]
  apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
  · exact fun n => (hw n).aestronglyMeasurable.mul hf.aestronglyMeasurable
  · exact hf.norm
  · intro n
    filter_upwards with x
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (hb n x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb n x).2
  filter_upwards with x
  apply tendsto_const_nhds.congr'
  filter_upwards [ht x] with i hi
  rw [hi]
  by_cases hx : x ∈ C <;> simp [hx]

theorem test_closed {ν : Measure X} {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g ν)
    (h : ∀ w : X → ℝ, Continuous w → (∀ x, w x ∈ Icc (0:ℝ) 1) →
      (∫ x, w x * f x ∂μ) ≤ ∫ x, w x * g x ∂ν)
    {C : Set X} (hc : IsClosed C) :
    (∫ x in C, f x ∂μ) ≤ ∫ x in C, g x ∂ν := by
  obtain ⟨χ,hχ,hb,hz,hone⟩ := cutoffs hc.isOpen_compl
  let w := fun n x => 1-χ n x
  have hw (n) : Continuous (w n) := continuous_const.sub (hχ n)
  have ha (n x) : w n x ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (hb n x).2,sub_le_self _ (hb n x).1⟩
  have ht (x) : (fun n => w n x) =ᶠ[atTop] (fun _ => C.indicator (fun _ => (1:ℝ)) x) := by
    by_cases hx : x ∈ C
    · exact Eventually.of_forall fun i => by simp [w,hx,hz i x (not_not.mpr hx)]
    filter_upwards [hone x hx] with n hn
    simp [w,hn,hx]
  exact le_of_tendsto_of_tendsto (closed_limit hf hc hw ha ht) (closed_limit hg hc hw ha ht)
    (Eventually.of_forall fun n => h _ (hw n) (ha n))

variable [IsFiniteMeasure μ]

theorem localize {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ w : X → ℝ, Continuous w → (∀ x, w x ∈ Icc (0:ℝ) 1) →
      (∫ x, w x * f x ∂μ) ≤ ∫ x, w x * g x ∂μ) : f ≤ᵐ[μ] g := by
  let A := {x | hg.aemeasurable.mk g x < hf.aemeasurable.mk f x}
  have hm : MeasurableSet A :=
    measurableSet_lt hg.aemeasurable.measurable_mk hf.aemeasurable.measurable_mk
  suffices μ A = 0 by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp this,hf.aemeasurable.ae_eq_mk,
      hg.aemeasurable.ae_eq_mk] with x hn h₁ h₂
    rw [h₁,h₂]
    exact le_of_not_gt hn
  by_contra hn
  obtain ⟨C,hC,hc,hp⟩ := hm.exists_lt_isClosed_of_ne_top (measure_ne_top _ _) (pos_iff_ne_zero.mpr hn)
  have ht : ∀ᵐ x ∂μ.restrict C, 0 < f x - g x := by
    filter_upwards [ae_restrict_mem hc.measurableSet,ae_restrict_of_ae hf.aemeasurable.ae_eq_mk,
      ae_restrict_of_ae hg.aemeasurable.ae_eq_mk] with x hx h₁ h₂
    rw [h₁,h₂,sub_pos]
    exact hC hx
  have hi : Integrable (fun x => f x - g x) (μ.restrict C) := (hf.sub hg).integrableOn
  have he : ∫ x in C, f x - g x ∂μ = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae (ht.mono fun _ hx => hx.le))
    rw [integral_sub hf.integrableOn hg.integrableOn]
    exact sub_nonpos.mpr (test_closed hf hg h hc)
  have hz := (integral_eq_zero_iff_of_nonneg_ae (ht.mono fun _ hx => hx.le) hi).mp he
  obtain ⟨x,_,hh,hx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hp.ne' (ht.and hz)
  exact hh.ne' hx

end Area

end Paper
end
