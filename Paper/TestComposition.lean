module

public import Paper.BlendArea

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Quadratic

open WithLp
variable {X I : Type*} [MeasurableSpace X] {μ : Measure X} [Fintype I]
    {a b : ℕ → X → I → ℝ} {f g : X → I → ℝ} {C : ℝ} {φ : ℕ → ℕ}

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] {σ : Measure Y} {F : ℕ → X → Y} {e : X → Y}
  {u : Y → I → ℝ}

/-! ## Composition with maps dominated by a common finite measure -/

structure DominatedMap (μ : Measure X) (σ : Measure Y) (C : ℝ) (e : X → Y) : Prop where
  measurable : Measurable e
  bound : μ.map e ≤ ENNReal.ofReal C • σ

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [BorelSpace Y] in
theorem DominatedMap.square (h : DominatedMap μ σ C e) (hu : MemLp u 2 σ) :
    MemLp (u ∘ e) 2 μ ∧ size μ (u ∘ e) ≤ (ENNReal.ofReal C).toReal * size σ u := by
  have ht := hu.smul_measure (c:=ENNReal.ofReal C) ENNReal.ofReal_ne_top
  have hb := ht.mono_measure h.bound
  refine ⟨hb.comp_of_map h.measurable.aemeasurable,?_⟩
  have he := integral_mono_measure h.bound (Eventually.of_forall fun _ => sq_nonneg _)
    (integrable ht)
  rw [integral_map h.measurable.aemeasurable (integrable hb).aestronglyMeasurable,
    integral_smul_measure,smul_eq_mul] at he
  exact he

variable [IsFiniteMeasure μ] [IsFiniteMeasure σ]

omit [FiniteDimensional ℝ Y] [NormedSpace ℝ Y] [IsFiniteMeasure σ] in
theorem compact_composition (hc : Continuous u) (hk : HasCompactSupport u)
    (he : Measurable e) (hF : ∀ᶠ i in atTop, Measurable (F i))
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (e x))) :
    Tendsto (fun i => size μ (u ∘ F i - u ∘ e)) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuous hc
  unfold size
  rw [← integral_zero (μ:=μ) (G:=ℝ)]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (B+B)^2)
  · exact hF.mono fun i hi => (((hc.measurable.comp hi).sub
      (hc.measurable.comp he)).norm.pow_const _).aestronglyMeasurable
  · filter_upwards with i
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (hB _) (hB _))) _
  · exact integrable_const _
  filter_upwards [ht] with x hx
  have hh := (((hc.tendsto _).comp hx).sub (tendsto_const_nhds (x:=u (e x)))).norm.pow 2
  simpa only [Pi.sub_apply,Function.comp_apply,sub_self,norm_zero,zero_pow two_ne_zero] using hh

theorem composition_limit (hc : 0 < C) (he : DominatedMap μ σ C e)
    (hF : ∀ᶠ i in atTop, DominatedMap μ σ C (F i))
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (e x))) (hu : MemLp u 2 σ) :
    Tendsto (fun i => size μ (u ∘ F i - u ∘ e)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun _ hl => Eventually.of_forall fun _ => hl.trans_le (pos _ _),?_⟩
  intro ε hε
  have hm : MemLp u (ENNReal.ofReal 2) σ := by simpa
  obtain ⟨v,hv,hv',hw,hv''⟩ := hm.exists_hasCompactSupport_integral_rpow_sub_le
    (show (0:ℝ) < 2 by norm_num) (show 0 < ε/16/C by positivity)
  have h₀ : MemLp v 2 σ := by simpa using hv''
  have h₁ : size σ (u-v) ≤ ε/16/C := by simpa [size] using hv'
  have hh (w : X → Y) (h : DominatedMap μ σ C w) :
      size μ (u ∘ w - v ∘ w) ≤ ε/16 := by
    have hp := (h.square (hu.sub h₀)).2
    rw [ENNReal.toReal_ofReal hc.le,mul_comm] at hp
    exact hp.trans ((le_div_iff₀ hc).mp h₁)
  have ht' := compact_composition hw hv he.measurable (hF.mono fun _ h => h.measurable) ht
  filter_upwards [ht'.eventually (gt_mem_nhds (show (0:ℝ) < ε/16 by positivity)),hF] with i hi hi'
  have ha := size_add ((hi'.square (hu.sub h₀)).1)
    ((hi'.square h₀).1.sub (he.square h₀).1)
  change size μ ((u ∘ F i - v ∘ F i) + (v ∘ F i - v ∘ e)) ≤ _ at ha
  rw [sub_add_sub_cancel] at ha
  have hb := size_sub ((hi'.square hu).1.sub (he.square h₀).1) (he.square (hu.sub h₀)).1
  change size μ ((u ∘ F i - v ∘ e) - (u ∘ e - v ∘ e)) ≤ _ at hb
  rw [sub_sub_sub_cancel_right] at hb
  change size μ (u ∘ F i - v ∘ e) ≤
    2 * (size μ (u ∘ F i - v ∘ F i) + size μ (v ∘ F i - v ∘ e)) at ha
  change size μ (u ∘ F i - u ∘ e) ≤
    2 * (size μ (u ∘ F i - v ∘ e) + size μ (u ∘ e - v ∘ e)) at hb
  linarith only [ha,hb,hh e he,hh (F i) hi',hi,hε]

end Quadratic
end Paper
end
