module

public import Paper.JointSolution

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Compound
open Matrix Metric Bochner Module
open scoped Matrix.Norms.Operator MatrixOrder ContDiff
variable {I J : Type*} [Fintype I] [Fintype J] {p : ℕ} {c C : ℝ}
    {A B M : Matrix I I ℝ} {v w : I → ℝ}

/-! ## Pulling back an insertion through a square root of the Hessian -/

theorem sup_norm_le (v : I → ℝ) : ‖v‖ ≤ Real.sqrt (v ⬝ᵥ v) := by
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  apply Real.le_sqrt_of_sq_le
  rw [Real.norm_eq_abs,sq_abs,pow_two]
  exact Finset.single_le_sum (f:=fun k => v k * v k) (fun _ _ => mul_self_nonneg _)
    (Finset.mem_univ i)

theorem gram_eval (H : Matrix J I ℝ) (v : I → ℝ) :
    eval (Hᵀ*H) v = (H *ᵥ v) ⬝ᵥ (H *ᵥ v) := by
  rw [eval,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]

theorem gram_bound [DecidableEq I] (h : ∀ i, (Mᵀ*M) i i ≤ C) (i j : I) :
    ‖M i j‖ ≤ Real.sqrt C := by
  have hh := sup_norm_le (M *ᵥ Pi.single j 1)
  rw [← gram_eval,eval,single_dotProduct] at hh
  simpa using ((norm_le_pi_norm (M *ᵥ Pi.single j 1) i).trans hh).trans
    (Real.sqrt_le_sqrt (by simpa using h j : _ ≤ C))

variable [LinearOrder I]

theorem rep_bound (C : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ M : Matrix I I ℝ, (∀ i j, ‖M i j‖ ≤ C) →
      ∀ z : Total I, ‖rep M z‖ ≤ D * ‖z‖ := by
  let S := (univ : Set I).pi fun _ => (univ : Set I).pi fun _ => closedBall (0:ℝ) C
  have hs : IsCompact S := isCompact_univ_pi fun _ =>
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hc : Continuous (fun p : (I → I → ℝ) × Total I => rep (Matrix.of p.1) p.2) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (rep_contDiffAt (n:=1) (N:=fun z : (I → I → ℝ) × Total I => Matrix.of z.1)
      (b:=Prod.snd) (fun _ _ => by simp only [Matrix.of_apply];fun_prop) contDiffAt_snd
      (x:=x)).continuousAt
  obtain ⟨D,hD⟩ := (hs.prod (isCompact_sphere (0:Total I) 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨|D|+1,by positivity,fun M hM z => ?_⟩
  by_cases hz : z = 0
  · simp [hz]
  have hh := hD ((fun i j => M i j),‖z‖⁻¹ • z)
    ⟨fun i _ j _ => mem_closedBall_zero_iff.mpr (hM i j),
      mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜:=ℝ) hz)⟩
  change ‖rep M (‖z‖⁻¹ • z)‖ ≤ D at hh
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_le_iff₀
    (norm_pos_iff.mpr hz),mul_comm] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
    (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _))

end Compound
end Paper
end
