module

public import Paper.TangentPartition
public import Paper.MatchLabels

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Cells
open Real Scalar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} {L : ι → E →L[ℝ] ℝ} {a b : ι → ℝ} {i j : ι} {x y : E}
    {r s : ℝ} {S : Set E}

variable {f g : E → ℝ} {J F G : Set E} {η : ℝ} {m k : ℕ}

/-! ## Continuous positive densities on bounded open convex cells -/

structure Patch (S : Set E) (f : E → ℝ) : Prop where
  open_set : IsOpen S
  convex : Convex ℝ S
  bounded : Bornology.IsBounded S
  nonempty : S.Nonempty
  cont : ContinuousOn f S
  pos : ∀ x ∈ S, 0 < f x
  bound : ∃ M : ℝ, ∀ x ∈ S, f x ≤ M

namespace Patch

theorem cut (h : Patch S f) (hj : IsOpen J) (hv : Convex ℝ J) (hn : J.Nonempty)
    (hs : J ⊆ S) : Patch J f := by
  obtain ⟨M,hM⟩ := h.bound
  exact ⟨hj,hv,h.bounded.subset hs,hn,h.cont.mono hs,fun x hx => h.pos x (hs hx),
    M,fun x hx => hM x (hs hx)⟩

theorem divide (h : Patch S f) (hr : 0 < r) : Patch S (fun x => f x/r) := by
  obtain ⟨M,hM⟩ := h.bound
  exact ⟨h.open_set,h.convex,h.bounded,h.nonempty,h.cont.div_const _,
    fun x hx => div_pos (h.pos x hx) hr,M/r,fun x hx => div_le_div_of_nonneg_right (hM x hx) hr.le⟩

theorem times [FiniteDimensional ℝ E] (h : Patch S f) (hc : Continuous g)
    (hp : ∀ x, 0 < g x) : Patch S (fun x => f x*g x) := by
  obtain ⟨M,hM⟩ := h.bound
  obtain ⟨N,hN⟩ := h.bounded.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨h.open_set,h.convex,h.bounded,h.nonempty,h.cont.mul hc.continuousOn,
    fun x hx => mul_pos (h.pos x hx) (hp x),M*N,fun x hx => ?_⟩
  exact mul_le_mul (hM x hx) ((le_abs_self _).trans (hN _ (subset_closure hx))) (hp _).le
    ((h.pos _ hx).le.trans (hM _ hx))

variable [MeasurableSpace E] [BorelSpace E]

def law (μ : Measure E) (S : Set E) (f : E → ℝ) :=
  (μ.restrict S).withDensity (fun x => ENNReal.ofReal (f x))

theorem law_int (h : Patch S f) (μ : Measure E) (g : E → ℝ) :
    ∫ x, g x ∂law μ S f = ∫ x in S, f x*g x ∂μ := by
  rw [law,integral_withDensity_eq_integral_toReal_smul₀
    (h.cont.aemeasurable h.open_set.measurableSet).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem h.open_set.measurableSet] with x hx
  rw [ENNReal.toReal_ofReal (h.pos _ hx).le,smul_eq_mul]

theorem law_set (h : Patch S f) (μ : Measure E) (hj : MeasurableSet J) (g : E → ℝ) :
    ∫ x in J, g x ∂law μ S f = ∫ x in S ∩ J, f x*g x ∂μ := by
  rw [← integral_indicator hj,h.law_int,inter_comm,
    ← Measure.restrict_restrict hj,← integral_indicator hj]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by simp [Set.indicator,mul_ite]

variable [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem integrable (h : Patch S f) : IntegrableOn f S μ := by
  obtain ⟨M,hM⟩ := h.bound
  refine IntegrableOn.of_bound h.bounded.measure_lt_top
    (h.cont.aestronglyMeasurable h.open_set.measurableSet) M ?_
  filter_upwards [ae_restrict_mem h.open_set.measurableSet] with x hx
  rw [Real.norm_eq_abs,abs_of_pos (h.pos x hx)]
  exact hM x hx

theorem total_pos (h : Patch S f) : 0 < ∫ x in S, f x ∂μ := by
  have hp : 0 ≤ᵐ[μ.restrict S] f := (ae_restrict_mem h.open_set.measurableSet).mono
    fun _ hx => (h.pos _ hx).le
  apply (setIntegral_pos_iff_support_of_nonneg_ae hp (h.integrable μ)).mpr
  exact (h.open_set.measure_pos μ h.nonempty).trans_le (measure_mono fun x hx =>
    ⟨(h.pos x hx).ne',hx⟩)

theorem law_ne (h : Patch S f) : law μ S f ≠ 0 := by
  intro he
  have hn := h.law_int μ (fun _ => 1)
  rw [he,integral_zero_measure] at hn
  simp only [mul_one] at hn
  exact (h.total_pos μ).ne hn

theorem law_integrable (h : Patch S f) (hc : Continuous g) (hp : ∀ x, 0 < g x) :
    Integrable g (law μ S f) := by
  rw [law,integrable_withDensity_iff_integrable_smul₀'
    (h.cont.aemeasurable h.open_set.measurableSet).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply ((h.times hc hp).integrable μ).congr
  filter_upwards [ae_restrict_mem h.open_set.measurableSet] with x hx
  rw [ENNReal.toReal_ofReal (h.pos _ hx).le,smul_eq_mul]

end Patch

end Cells
end Paper
end
