module

public import Paper.SmoothApproximation

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped Pointwise RealInnerProductSpace ContDiff NNReal
noncomputable section
namespace Paper
namespace Minors

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    {n m : ℕ} {f g ψ : X → ℝ} {x v w : X} {C : ℝ≥0}

open ContinuousLinearMap
open scoped Convolution

variable [HasContDiffBump X]

/-! ## Uniform Lipschitz bounds under convolution -/

theorem smooth_lip (hf : LipschitzWith C f) (n : ℕ) : LipschitzWith C (smooth μ n f) := by
  apply lipschitzWith_of_nnnorm_fderiv_le ((smooth_all hf.continuous n).differentiable (by simp))
  intro x
  apply NNReal.coe_le_coe.mp
  apply ContinuousLinearMap.opNorm_le_bound _ (NNReal.coe_nonneg C)
  intro v
  change ‖dir (smooth μ n f) v x‖ ≤ _
  rw [smooth_dir hf,smooth,convolution_def]
  refine le_trans (norm_integral_le_of_norm_le
    ((kernel (X:=X) n).integrable_normed.mul_const ((C:ℝ)*‖v‖)) ?_) ?_
  · filter_upwards with t
    rw [lsmul_apply,smul_eq_mul,norm_mul,Real.norm_of_nonneg
      ((kernel (X:=X) n).nonneg_normed t)]
    exact mul_le_mul_of_nonneg_left (dir_bound hf v _) ((kernel n).nonneg_normed _)
  rw [integral_mul_const,ContDiffBump.integral_normed,one_mul]

theorem smooth_bound (hf : LipschitzWith C f) (x : X) (n : ℕ) :
    ‖smooth μ n f x‖ ≤ ‖f x‖ + C := by
  have hh := smooth_error (μ:=μ) hf x n
  have he : (kernel (X:=X) n).rOut ≤ 1 := by
    exact div_le_self zero_le_one (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hg : dist (smooth μ n f x) (f x) ≤ C := hh.trans
    (mul_le_of_le_one_right (NNReal.coe_nonneg _) he)
  rw [dist_eq_norm] at hg
  rw [add_comm]
  exact (sub_le_iff_le_add.mp ((norm_sub_norm_le _ _).trans hg))

end Minors
end Paper
end
