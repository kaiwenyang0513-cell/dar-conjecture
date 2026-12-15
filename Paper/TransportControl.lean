module

public import Paper.UpperFatou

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

/-! ## Energy control for a transported density -/

omit [MeasurableSpace X] in
theorem base_bound (M : X → Op I) (a : X → Total I) (x : X) :
    ‖base M a x‖ ≤ (Fintype.card (Finset I):ℝ)*‖M x‖*‖a x‖^2 := by
  refine (dot_bound (a x) (M x (a x))).trans ((mul_le_mul_of_nonneg_left ((M x).le_opNorm (a x))
    (by positivity)).trans ?_)
  exact le_of_eq (by ring)

omit [MeasurableSpace X] in
theorem base_diff (M N : X → Op I) (a : X → Total I) (x : X) :
    base (N-M) a x = base N a x - base M a x := by
  rw [base,Pi.sub_apply,_root_.sub_apply,dotProduct_sub,base,base]

omit [MeasurableSpace X] in
theorem base_pos {x : X} (hp : ∀ z : Total I, z ≠ 0 → 0 < z ⬝ᵥ M x z) (a : X → Total I) :
    0 ≤ base M a x := by
  by_cases h : a x = 0
  · simp [base,h]
  exact (hp _ h).le

theorem moved_integrable (hn : AEStronglyMeasurable N μ) (hb : ∀ᵐ x ∂μ, ‖N x‖ ≤ C)
    (ha : MemLp a 2 μ) : Integrable (base N a) μ :=
  dot_integrable ha (multiply ha hn hb)

theorem Minimizes.comparison (ha : Minimizes μ M S a)
    (hn : AEStronglyMeasurable N μ) (hb : ∀ᵐ x ∂μ, ‖N x‖ ≤ C)
    (hc : ∀ b ∈ S, c ≤ value μ N b) : c ≤ value μ N a := by
  obtain ⟨z,hz,ht⟩ := ha.limit
  exact ge_of_tendsto
    (dot_limit (w:=fun n x => N x (z n x)) ha.finite (multiply ha.finite hn hb) ht
      ((ht.multiply hn hb).congr fun n => Eventually.of_forall fun x => map_sub (N x) _ _))
    (Eventually.of_forall fun n => hc _ (hz n))

omit [MeasurableSpace X] in
theorem compare_cost {x : X} (hs : 0 < s) (hs' : s ≤ 1) (hC : 0 < C)
    (h₀ : 0 ≤ base M a x) (hM : ‖M x‖ ≤ C) (hN : ‖N x - M x‖ ≤ C*s)
    (hρ : ρ x ∈ Icc 0 (1+C*s)) :
    (base (ρ • N) a x - base M a x)/s ≤
      ((Fintype.card (Finset I):ℝ)*(C+2*C^2))*‖a x‖^2 := by
  let D := (Fintype.card (Finset I):ℝ)
  have hp : 0 ≤ D := Nat.cast_nonneg _
  have hu : base M a x ≤ D*C*‖a x‖^2 :=
    (le_abs_self _).trans ((base_bound M a x).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM hp) (sq_nonneg _)))
  have he : base N a x - base M a x ≤ D*(C*s)*‖a x‖^2 := by
    rw [← base_diff]
    exact (le_abs_self _).trans ((base_bound (N-M) a x).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN hp) (sq_nonneg _)))
  have hρ' : ρ x ≤ 1+C := hρ.2.trans (by linarith [mul_le_of_le_one_right hC.le hs'])
  have hz := (mul_le_mul_of_nonneg_left he hρ.1).trans (mul_le_mul_of_nonneg_right hρ' (by positivity))
  have hq := mul_le_mul (sub_le_iff_le_add'.mpr hρ.2 : ρ x-1 ≤ C*s) hu h₀ (by positivity)
  have ht : base (ρ • N) a x = ρ x * base N a x := by
    change a x ⬝ᵥ (ρ x • N x) (a x) = _
    rw [_root_.smul_apply,dotProduct_smul,smul_eq_mul,base]
  rw [ht,div_le_iff₀ hs]
  change _ ≤ D * _ * _ * _
  linarith

end Minimum

end Bochner
end Paper
end
