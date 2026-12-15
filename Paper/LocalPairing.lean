module

public import Paper.IntegralPairing

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Bochner
open Compound
variable {I J : Type*} [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]
    {p : ℕ} {i j k : I} {A B C R : Matrix I I ℝ}

open MeasureTheory Quadratic Metric
variable {X : Type*} [TopologicalSpace X] {S : Set X} {L : X → Op I}

/-! ## Uniform lower bounds for the metric on compact subsets -/

theorem coercive (hs : IsCompact S) (hl : ContinuousOn L S)
    (hp : ∀ x ∈ S, ∀ a : Total I, a ≠ 0 → 0 < a ⬝ᵥ L x a) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ S, ∀ a : Total I, c*‖a‖^2 ≤ a ⬝ᵥ L x a := by
  let K := S ×ˢ sphere (0:Total I) 1
  let g : X × Total I → ℝ := fun p => p.2 ⬝ᵥ L p.1 p.2
  have hk : IsCompact K := hs.prod (isCompact_sphere _ _)
  have hd : Continuous (fun p : Total I × Total I => p.1 ⬝ᵥ p.2) :=
    continuous_fst.dotProduct continuous_snd
  have hm : ContinuousOn (fun p : X × Total I => L p.1 p.2) K :=
    (hl.comp continuous_fst.continuousOn (fun _ h => h.1)).clm_apply continuous_snd.continuousOn
  have hg : ContinuousOn g K := hd.comp_continuousOn (continuous_snd.continuousOn.prodMk hm)
  have hg' (p) (h : p ∈ K) : 0 < g p :=
    hp _ h.1 _ (norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp h.2).trans_ne one_ne_zero))
  have hd : ∃ c : ℝ, 0 < c ∧ ∀ z ∈ K, c ≤ g z := by
    rcases K.eq_empty_or_nonempty with he|hne
    · exact ⟨1,zero_lt_one,by simp [he]⟩
    obtain ⟨p,hp',hm⟩ := hk.exists_isMinOn hne hg
    exact ⟨_,hg' p hp',fun _ hz => hm hz⟩
  obtain ⟨c,hc,hh⟩ := hd
  refine ⟨c,hc,fun x hx a => ?_⟩
  by_cases ha : a = 0
  · simp [ha]
  have hn := norm_pos_iff.mpr ha
  have hm := hh (x,‖a‖⁻¹ • a) ⟨hx,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ hn.ne'])⟩
  simp only [g,map_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul] at hm
  rw [← mul_assoc,← sq,inv_pow,inv_mul_eq_div,le_div_iff₀ (sq_pos_of_pos hn)] at hm
  exact hm

theorem inverse_bound (hs : IsCompact S) (hl : ContinuousOn L S)
    (hp : ∀ x ∈ S, ∀ a : Total I, a ≠ 0 → 0 < a ⬝ᵥ L x a) :
    ∃ C : ℝ, ∀ x ∈ S, ∀ a : Total I, ‖a‖ ≤ C * ‖L x a‖ := by
  obtain ⟨c,hc,hm⟩ := coercive hs hl hp
  refine ⟨(Fintype.card (Finset I):ℝ)/c,fun x hx a => ?_⟩
  by_cases ha : a = 0
  · simp [ha]
  have hh := (hm x hx a).trans ((le_abs_self _).trans (dot_bound a (L x a)))
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr ha)
  linarith

variable [MeasurableSpace X] [OpensMeasurableSpace X] [T2Space X] {μ : Measure X}
  {a : X → Total I} {b : ℕ → X → Total I}

theorem pairing_limit (hs : IsCompact S) (hl : ContinuousOn L S)
    (ha : MemLp a 2 (μ.restrict S)) (hb : Small (μ.restrict S) (fun n => a - b n)) :
    Tendsto (fun n => ∫ x in S, b n x ⬝ᵥ L x (b n x) ∂μ) atTop
      (𝓝 (∫ x in S, a x ⬝ᵥ L x (a x) ∂μ)) := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hl
  have hm := hl.aestronglyMeasurable (μ:=μ) hs.measurableSet
  have hu : ∀ᵐ x ∂μ.restrict S, ‖L x‖ ≤ C := (ae_restrict_mem hs.measurableSet).mono hC
  exact dot_limit (w:=fun n x => L x (b n x)) ha (multiply ha hm hu) hb
    ((hb.multiply hm hu).congr fun n => Eventually.of_forall fun x => map_sub (L x) _ _)

omit [LinearOrder I] in
theorem square_on_compact [IsFiniteMeasureOnCompacts μ] (hs : IsCompact S)
    (ha : ContinuousOn a S) : MemLp a 2 (μ.restrict S) :=
  (memLp_two_iff_integrable_sq_norm (ha.aestronglyMeasurable hs.measurableSet)).mpr
    ((ha.norm.pow 2).integrableOn_compact hs)

end Bochner
end Paper
end
