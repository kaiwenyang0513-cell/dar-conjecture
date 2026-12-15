module

public import Paper.CostStability

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Compound

variable {I J K : Type*}
    [Fintype I] [Fintype J] [Fintype K] {p : ℕ}

open scoped MatrixOrder

open MeasureTheory
open scoped ENNReal
variable {A B : Matrix I I ℝ} {H : Matrix I J ℝ} {R : Matrix J I ℝ} {v w : I → ℝ}
    {c : ℝ} {C : ℝ≥0∞}

variable {X : Type*} [LinearOrder I] [LinearOrder J] {S : Set X} {M : X → Matrix I I ℝ} {k : X → ℝ}

/-! ## Recovery on a relatively compact smaller domain by smooth representatives -/

open Quadratic
variable [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {f g : X → Idx I p → ℝ} {W : ℝ≥0∞}

theorem cost_difference (hμ : ∀ᵐ x ∂μ, x ∈ S)
    (hk : Continuous k) (hm : Continuous M) (hp : ∀ x ∈ S, (M x).PosDef)
    (hf : Measurable f) (hg : Measurable g) (hi : MemLp (f-g) 2 μ)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hb : ∀ x ∈ S, ∀ v : Idx I p → ℝ,
      ENNReal.ofReal (k x) * cost (lift p (M x)) v ≤ ENNReal.ofReal (C * ‖v‖^2)) :
    (∫⁻ x, weighted k M g x ∂μ) ≤ ENNReal.ofReal (1+c)*(∫⁻ x, weighted k M f x ∂μ) +
      ENNReal.ofReal (1+c⁻¹) * ENNReal.ofReal (C * size μ (f-g)) := by
  have hm₁ := weighted_meas hk hm hf
  have hm₂ := weighted_meas hk hm (hf.sub hg)
  have he : (∫⁻ x, weighted k M (f-g) x ∂μ) ≤ ENNReal.ofReal (C * size μ (f-g)) := by
    rw [size,← integral_const_mul,ofReal_integral_eq_lintegral_ofReal
      ((Quadratic.integrable hi).const_mul C) (Eventually.of_forall fun _ =>
        mul_nonneg hC.le (sq_nonneg _))]
    exact lintegral_mono_ae (hμ.mono fun x hx => hb x hx _)
  refine le_trans ?_ (add_le_add_right (mul_le_mul_right he _) _)
  rw [← lintegral_const_mul _ hm₁,← lintegral_const_mul _ hm₂,
    ← lintegral_add_left (f:=fun x => ENNReal.ofReal (1+c)*weighted k M f x) (measurable_const.mul hm₁)]
  exact lintegral_mono_ae (hμ.mono fun x hx => weighted_split (hp _ hx) hc _ _ _)

theorem cost_approximation {g : ℕ → X → Idx I p → ℝ} (hs : IsCompact S) (hμ : ∀ᵐ x ∂μ, x ∈ S)
    (hk : Continuous k) (hm : Continuous M) (hp : ∀ x ∈ S, (M x).PosDef)
    (hf : Measurable f) (hg : ∀ n, Measurable (g n)) (hi : Small μ (fun n => f - g n))
    (hw : (∫⁻ x, weighted k M f x ∂μ) < W) :
    ∀ᶠ n in atTop, (∫⁻ x, weighted k M (g n) x ∂μ) < W := by
  obtain ⟨c,hc,hc'⟩ := slack hw
  obtain ⟨C,hC,hb⟩ := compact_cost hs hk hm hp p
  have ht := ENNReal.Tendsto.const_mul (a:=ENNReal.ofReal (1+c⁻¹))
    (ENNReal.tendsto_ofReal (hi.2.const_mul C)) (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero,ENNReal.ofReal_zero,mul_zero] at ht
  have hh := (tendsto_const_nhds (x:=ENNReal.ofReal (1+c) *
    ∫⁻ x, weighted k M f x ∂μ)).add ht
  rw [add_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds hc')] with n hn
  exact (cost_difference hμ hk hm hp hf (hg n) (hi.1 n) hc hC hb).trans_lt hn

end Compound
end Paper
end
