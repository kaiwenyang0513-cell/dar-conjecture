module

public import Paper.CommonRecovery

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

/-! ## The inverse cost controls every coefficient, even at a singular matrix -/

theorem coefficient_lower (hc : 0 < c) (i : I) (hi : A i i ≤ c) (v : I → ℝ) :
    ENNReal.ofReal (c⁻¹ * (v i)^2) ≤ cost A v := by
  classical
  apply le_trans _ (payoff_le _ _ ((v i / c) • Pi.single i 1))
  apply ENNReal.ofReal_le_ofReal
  rw [payoff,eval,dotProduct_smul,dotProduct_single,mulVec_smul,smul_dotProduct,
    dotProduct_smul,mulVec_single_one,single_dotProduct,col_apply]
  simp only [smul_eq_mul,mul_one,one_mul]
  have h := mul_le_mul_of_nonneg_right hi (sq_nonneg (v i))
  field_simp
  linarith

theorem norm_lower (hc : 0 < c) (ha : ∀ i, A i i ≤ c) (v : I → ℝ) :
    ENNReal.ofReal (c⁻¹ * ‖v‖^2) ≤ cost A v := by
  by_cases hv : cost A v = ∞
  · rw [hv];exact le_top
  have he : ‖v‖ ≤ Real.sqrt (c * (cost A v).toReal) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    apply Real.le_sqrt_of_sq_le
    rw [Real.norm_eq_abs,sq_abs,← inv_mul_le_iff₀ hc]
    exact (ENNReal.ofReal_le_iff_le_toReal hv).mp (coefficient_lower hc i (ha i) v)
  rw [ENNReal.ofReal_le_iff_le_toReal hv,inv_mul_le_iff₀ hc]
  exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr he |>.trans_eq
    (Real.sq_sqrt (by positivity))

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → I → ℝ}
    {g : X → ℝ≥0∞}

theorem l2_lower (hc : 0 < c) (h : ∀ᵐ x ∂μ, ENNReal.ofReal (c * ‖f x‖^2) ≤ g x)
    (hm : AEStronglyMeasurable f μ) (hi : (∫⁻ x, g x ∂μ) ≠ ∞) :
    MemLp f 2 μ ∧ ENNReal.ofReal (c * Quadratic.size μ f) ≤ ∫⁻ x, g x ∂μ := by
  have hl := lintegral_mono_ae h
  have h₀ : ∀ᵐ x ∂μ, 0 ≤ c*‖f x‖^2 :=
    Eventually.of_forall fun _ => mul_nonneg hc.le (sq_nonneg _)
  have hh : Integrable (fun x => c*‖f x‖^2) μ :=
    ⟨(hm.norm.pow 2).const_mul _,(hasFiniteIntegral_iff_ofReal h₀).mpr
      (hl.trans_lt (lt_top_iff_ne_top.mpr hi))⟩
  refine ⟨(memLp_two_iff_integrable_sq_norm hm).mpr ?_,?_⟩
  · simpa only [inv_mul_cancel_left₀ hc.ne'] using hh.const_mul c⁻¹
  rw [Quadratic.size,← integral_const_mul,ofReal_integral_eq_lintegral_ofReal hh h₀]
  exact hl

end Compound
end Paper
end
