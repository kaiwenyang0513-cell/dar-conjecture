module

public import Paper.TransportControl

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Bochner
open Compound
variable {I J : Type*} [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]
    {p : ℕ} {i j k : I} {A B C R : Matrix I I ℝ}

namespace Minimum
open MeasureTheory Quadratic
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {M : X → Op I}
    {a b : X → Total I} {z : ℕ → X → Total I} {S : Set (X → Total I)}

open Paper.Barrier
variable {N : X → Op I} {c s C : ℝ} {ρ : X → ℝ}

/-! ## Passing a one-sided comparison to the completed minimum -/

structure Controlled (μ : Measure X) (M N : X → Op I) (ρ : X → ℝ) (s C : ℝ) : Prop where
  time : 0 < s
  small : s ≤ 1
  const_pos : 0 < C
  measurable : AEStronglyMeasurable N μ
  scalar : AEStronglyMeasurable ρ μ
  bounds : ∀ᵐ x ∂μ, ‖M x‖ ≤ C ∧ ‖N x - M x‖ ≤ C*s ∧ ρ x ∈ Icc 0 (1+C*s)

abbrev expense (I : Type*) [Fintype I] (C : ℝ) :=
  (Fintype.card (Finset I):ℝ)*(C+2*C^2)

namespace Controlled

theorem moved (h : Controlled μ M N ρ s C) :
    ∀ᵐ x ∂μ, ‖(ρ • N) x‖ ≤ (1+C)*(C+C) := by
  have hc := h.const_pos
  have ht := mul_le_of_le_one_right hc.le h.small
  filter_upwards [h.bounds] with x hx
  change ‖ρ x • N x‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hx.2.2.1]
  exact mul_le_mul (hx.2.2.2.trans (by linarith))
    ((norm_le_norm_sub_add (N x) (M x)).trans
      (add_le_add (hx.2.1.trans ht) hx.1)) (norm_nonneg _) (by positivity)

theorem lower (h : Controlled μ M N ρ s C) (hm : Uniform μ M)
    (ha : Minimizes μ M S a) (hc : ∀ b ∈ S, c ≤ value μ (ρ • N) b) :
    Integrable (fun x => (base (ρ • N) a x - base M a x)/s) μ ∧
    (c - least μ M S)/s ≤ ∫ x, (base (ρ • N) a x - base M a x)/s ∂μ ∧
    ∀ᵐ x ∂μ, (base (ρ • N) a x - base M a x)/s ≤ expense I C * ‖a x‖^2 := by
  have hn := h.scalar.smul h.measurable
  have hj := moved_integrable hn h.moved ha.finite
  have hi : Integrable (base M a) μ := hm.integrable ha.finite ha.finite
  refine ⟨(hj.sub hi).div_const _,?_,?_⟩
  · rw [integral_div,integral_sub hj hi,← ha.value_eq]
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (ha.comparison hn h.moved hc) _) h.time.le
  obtain ⟨d,hd,hb⟩ := hm.positive
  filter_upwards [hb,h.bounds] with x hx hh
  exact compare_cost h.time h.small h.const_pos
    ((mul_nonneg hd.le (sq_nonneg _)).trans (hx _)) hh.1 hh.2.1 hh.2.2

theorem reverse (h : Controlled μ M N ρ s C) (hm : Uniform μ M)
    (ha : Minimizes μ M S a) (hc : ∀ b ∈ S, c ≤ value μ (ρ • N) b)
    {d : ℝ} (hd : 0 < d) (hb : d*size μ a ≤ value μ M a) :
    c ≤ (1 + expense I C / d * s) * least μ M S := by
  obtain ⟨hi,hl,hu⟩ := h.lower hm ha hc
  have ht := hl.trans (integral_mono_ae hi
    ((Quadratic.integrable ha.finite).const_mul _) hu)
  rw [integral_const_mul,div_le_iff₀ h.time,sub_le_iff_le_add] at ht
  apply ht.trans
  rw [add_mul,one_mul,add_comm,← ha.value_eq]
  apply add_le_add_right
  rw [show expense I C / d * s * value μ M a = expense I C * (value μ M a/d) * s by ring]
  have hp : 0 ≤ expense I C := by
    have hC := h.const_pos
    unfold expense
    positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((le_div_iff₀' hd).mpr hb) hp) h.time.le

end Controlled

theorem derivative_bound {N : ℝ → X → Op I} {ρ : ℝ → X → ℝ} {H : ℝ → ℝ} {r : X → ℝ}
    (hm : Uniform μ M) (ha : Minimizes μ M S a)
    (h : ∀ᶠ s in 𝓝[>] (0:ℝ), Controlled μ M (N s) (ρ s) s C)
    (hb : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ b ∈ S, H s ≤ value μ (ρ s • N s) b)
    (hc : ∀ᶠ s in 𝓝[>] (0:ℝ), c ≤ (H s - least μ M S)/s)
    (hd : ∀ᵐ x ∂μ, base (ρ 0 • N 0) a x = base M a x ∧
      HasDerivAt (fun s => base (ρ s • N s) a x) (r x) 0) :
    Integrable r μ ∧ c ≤ ∫ x, r x ∂μ := by
  refine upper_limit (l:=𝓝[>] (0:ℝ))
    (a:=fun s x => (base (ρ s • N s) a x - base M a x)/s)
    ((Quadratic.integrable ha.finite).const_mul (expense I C)) ?_ ?_
  · filter_upwards [h,hb,hc] with s hs hp hq
    obtain ⟨hi,h₁,h₂⟩ := hs.lower hm ha hp
    exact ⟨hi,hq.trans h₁,h₂⟩
  filter_upwards [hd] with x hx
  simpa only [zero_add,hx.1,smul_eq_mul,← div_eq_inv_mul] using hx.2.tendsto_slope_zero_right

end Minimum

end Bochner
end Paper
end
