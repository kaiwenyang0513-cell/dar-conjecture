module

public import Paper.SquareProducts
public import Paper.DualDivergence

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Bochner
open Compound
variable {I J : Type*} [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]
    {p : ℕ} {i j k : I} {A B C R : Matrix I I ℝ}

/-! ## Continuity of bilinear integrals in the mean square topology -/

open MeasureTheory Quadratic
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {a b : X → Total I}
    {z : ℕ → X → Total I}

omit [LinearOrder I] in
theorem dot_bound (a b : Total I) :
    ‖a ⬝ᵥ b‖ ≤ (Fintype.card (Finset I):ℝ)*‖a‖*‖b‖ := by
  rw [mul_assoc,dotProduct]
  refine (norm_sum_le _ _).trans ?_
  simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => ‖a i*b i‖) (‖a‖*‖b‖)
    (fun i _ => by
      rw [norm_mul]
      exact mul_le_mul (norm_le_pi_norm _ _) (norm_le_pi_norm _ _) (norm_nonneg _) (norm_nonneg _))

omit [LinearOrder I] in
theorem dot_integrable (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    Integrable (fun x => a x ⬝ᵥ b x) μ := by
  apply ((product ha hb).const_mul (Fintype.card (Finset I):ℝ)).mono'
  · have h : Continuous (fun p : Total I × Total I => p.1 ⬝ᵥ p.2) :=
      continuous_fst.dotProduct continuous_snd
    exact h.comp_aestronglyMeasurable (ha.aestronglyMeasurable.prodMk hb.aestronglyMeasurable)
  filter_upwards with x
  rw [← mul_assoc]
  exact dot_bound _ _

omit [LinearOrder I] in
theorem dot_small (hz : Small μ z) {b : ℕ → X → Total I}
    (hb : ∀ n, MemLp (b n) 2 μ) {C : ℝ} (hh : ∀ᶠ n in atTop, size μ (b n) ≤ C) :
    Tendsto (fun n => ∫ x, z n x ⬝ᵥ b n x ∂μ) atTop (𝓝 0) := by
  let k := (Fintype.card (Finset I):ℝ)
  have ht := (hz.2.sqrt.mul_const (Real.sqrt C)).const_mul k
  rw [Real.sqrt_zero,zero_mul,mul_zero] at ht
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hh] with n hn
  refine (norm_integral_le_of_norm_le ((product (hz.1 n) (hb n)).const_mul k) ?_).trans ?_
  · filter_upwards with x
    rw [← mul_assoc]
    exact dot_bound _ _
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left ((cauchy (hz.1 n) (hb n)).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hn) (Real.sqrt_nonneg _))) (Nat.cast_nonneg _)

omit [LinearOrder I] in
theorem dot_limit {w : ℕ → X → Total I}
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (hz : Small μ (fun n => a - z n)) (hw : Small μ (fun n => b - w n)) :
    Tendsto (fun n => ∫ x, z n x ⬝ᵥ w n x ∂μ) atTop (𝓝 (∫ x, a x ⬝ᵥ b x ∂μ)) := by
  have hu (n) : MemLp (z n) 2 μ := by simpa using ha.sub (hz.1 n)
  have ht : ∀ᶠ n in atTop, size μ (z n) ≤ 2*(size μ a + 1) := by
    filter_upwards [hz.2.eventually (gt_mem_nhds zero_lt_one)] with n hn
    have hi := size_sub ha (hz.1 n)
    dsimp only at hn hi
    rw [sub_sub_cancel] at hi
    linarith
  have h₁ := dot_small hz (b:=fun _ => b) (fun _ => hb)
    (C:=size μ b) (Eventually.of_forall fun _ => le_rfl)
  have h₂ := dot_small hw hu ht
  have hh := (tendsto_const_nhds (x:=∫ x, a x ⬝ᵥ b x ∂μ)).sub (h₁.add h₂)
  rw [add_zero,sub_zero] at hh
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  rw [← integral_add (dot_integrable (hz.1 n) hb) (dot_integrable (hw.1 n) (hu n))]
  have hm := (dot_integrable (hz.1 n) hb).add (dot_integrable (hw.1 n) (hu n))
  rw [← integral_sub (dot_integrable ha hb) (show Integrable (fun x =>
    (a-z n) x ⬝ᵥ b x + (b-w n) x ⬝ᵥ z n x) μ from hm)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only [Pi.sub_apply]
  rw [sub_dotProduct,sub_dotProduct,dotProduct_comm (b x),
    dotProduct_comm (w n x)]
  ring

end Bochner
end Paper
end
