module

public import Paper.CostConvergence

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

/-! ## A small mean-square change of a trial only changes the upper bound by a small amount -/

omit [LinearOrder I] in
theorem eval_split (h : A.PosSemidef) (hc : 0 < c) (v w : I → ℝ) :
    eval A w ≤ (1+c)*eval A v + (1+c⁻¹)*eval A (v-w) := by
  have hp := eval_nonneg h (w - v - c • v)
  simp only [eval,mulVec_sub,mulVec_smul,sub_dotProduct,dotProduct_sub,smul_dotProduct,
    dotProduct_smul,smul_eq_mul] at hp ⊢
  field_simp
  linarith

theorem weighted_split {x : X} (h : (M x).PosDef) (hc : 0 < c)
    (k : X → ℝ) (f g : X → Idx I p → ℝ) :
    weighted k M g x ≤ ENNReal.ofReal (1+c) * weighted k M f x +
      ENNReal.ofReal (1+c⁻¹) * weighted k M (f-g) x := by
  have hh := (lift_pd p h).inv.posSemidef
  simp only [weighted,cost_positive (lift_pd p h),Pi.sub_apply]
  rw [mul_left_comm _ (ENNReal.ofReal (k x)),mul_left_comm (ENNReal.ofReal (1+c⁻¹)) (ENNReal.ofReal (k x)),← mul_add]
  apply mul_le_mul_right
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (mul_nonneg (by positivity) (eval_nonneg hh _))
      (mul_nonneg (by positivity) (eval_nonneg hh _))]
  exact ENNReal.ofReal_le_ofReal (eval_split hh hc _ _)

theorem slack {r s : ℝ≥0∞} (h : r < s) :
    ∃ c : ℝ, 0 < c ∧ ENNReal.ofReal (1+c)*r < s := by
  have ht : Tendsto (fun c : ℝ => ENNReal.ofReal (1+c) * r) (𝓝[>] 0) (𝓝 r) := by
    have hh := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal
      ((tendsto_const_nhds (x:=(1:ℝ))).add (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)))
      (Or.inr h.ne_top)
    simpa using hh
  have hp : ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c := self_mem_nhdsWithin
  exact (hp.and (ht.eventually (gt_mem_nhds h))).exists

end Compound
end Paper
end
