module

public import Paper.Compound
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Compound

open scoped MatrixOrder

variable {I J : Type*} [Fintype I] [Fintype J] {A B : Matrix I I ℝ}

/-! ## Order, congruence and real quadratic forms -/

def eval (A : Matrix I I ℝ) (v : I → ℝ) := v ⬝ᵥ A *ᵥ v

theorem eval_nonneg (h : A.PosSemidef) (x : I → ℝ) : 0 ≤ eval A x := by
  simpa only [star_trivial,eval] using h.dotProduct_mulVec_nonneg x

theorem eval_pos (h : A.PosDef) {x : I → ℝ} (hx : x ≠ 0) : 0 < eval A x := by
  simpa only [star_trivial,eval] using h.dotProduct_mulVec_pos hx

theorem eval_mono (h : A ≤ B) (x : I → ℝ) : eval A x ≤ eval B x := by
  have h' := eval_nonneg (Matrix.le_iff.mp h) x
  rwa [eval,Matrix.sub_mulVec,dotProduct_sub,sub_nonneg] at h'

theorem eval_congr (M : Matrix I J ℝ) (A : Matrix I I ℝ) (x : J → ℝ) :
    eval (Mᵀ * A * M) x = eval A (M *ᵥ x) := by
  rw [eval,eval,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec x,vecMul_transpose]

theorem eval_diag [DecidableEq I] (v x : I → ℝ) :
    eval (diagonal v) x = ∑ i, (x i)^2 * v i := by
  unfold eval dotProduct
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal]
  ring

theorem congr_psd (h : A.PosSemidef) (M : Matrix I J ℝ) : (Mᵀ * A * M).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using h.conjTranspose_mul_mul_same M

theorem congr_mono (h : A ≤ B) (M : Matrix I J ℝ) : Mᵀ * A * M ≤ Mᵀ * B * M := by
  simpa only [Matrix.le_iff,Matrix.mul_sub,Matrix.sub_mul] using congr_psd (Matrix.le_iff.mp h) M

variable [DecidableEq I]

theorem congr_pd (h : A.PosDef) (hB : IsUnit B) : (Bᵀ * A * B).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    h.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hB)

theorem gram (ha : A.PosSemidef) : ∃ M : Matrix I I ℝ, A = Mᵀ*M := by
  have hm : (CFC.sqrt A).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  exact ⟨CFC.sqrt A,by rw [hm.isHermitian.isSymm.eq,CFC.sqrt_mul_sqrt_self A ha.nonneg]⟩

theorem gram_unit (ha : A.PosDef) : ∃ M : Matrix I I ℝ, IsUnit M ∧ A = Mᵀ*M := by
  obtain ⟨M,hM⟩ := gram ha.posSemidef
  have h := ha.isUnit
  rw [hM,isUnit_iff_isUnit_det,det_mul,IsUnit.mul_iff] at h
  exact ⟨M,(isUnit_iff_isUnit_det _).mpr h.2,hM⟩

theorem unit_right (h : IsUnit A) : A * A⁻¹ = 1 := mul_nonsing_inv A ((isUnit_iff_isUnit_det _).mp h)
theorem unit_left (h : IsUnit A) : A⁻¹ * A = 1 := nonsing_inv_mul A ((isUnit_iff_isUnit_det _).mp h)
theorem unit_inv (h : IsUnit A) : A⁻¹⁻¹ = A := nonsing_inv_nonsing_inv A ((isUnit_iff_isUnit_det _).mp h)

theorem diag_inv {v : I → ℝ} (hv : ∀ i, 0 < v i) :
    (diagonal v)⁻¹ = diagonal (fun i => (v i)⁻¹) := by
  apply inv_eq_left_inv
  rw [diagonal_mul_diagonal]
  simpa only [inv_mul_cancel₀ (hv _).ne'] using (diagonal_one (n:=I) (α:=ℝ))

end Compound
end Paper
end
