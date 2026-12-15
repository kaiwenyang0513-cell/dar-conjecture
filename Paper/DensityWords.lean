module

public import Paper.Cofactors

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Compound

variable {I J K : Type*} [LinearOrder I] [LinearOrder J] [LinearOrder K]
    [Fintype I] [Fintype J] [Fintype K] {p : ℕ}

open scoped MatrixOrder

variable {q : ℕ} (h : p + q = Fintype.card I)

/-! ## The rank-one terms of a mixed density -/

theorem outer_sum {M N : Type*} [Fintype M] [DecidableEq M]
    (C : Matrix M N ℝ) (w : M → ℝ) :
    Cᵀ * diagonal w * C = ∑ i, w i • vecMulVec (C i) (C i) := by
  ext s t
  rw [Matrix.mul_apply,Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_diagonal,transpose_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply]
  ring

theorem density_words {D : J → Matrix I I ℝ} (hD : ∀ j, (D j).PosSemidef) :
    ∃ C : Idx (J ×ₗ I) q → Idx I p → ℝ, ∀ a : J → ℝ,
      cofactor h (∑ j, a j • D j) = ∑ s : Idx (J ×ₗ I) q,
        (∏ i : Fin q, a (ofLex (pick s i)).1) • vecMulVec (C s) (C s) := by
  obtain ⟨M,hM⟩ := expansion q hD
  refine ⟨M * hodge h,fun a => ?_⟩
  rw [cofactor,hM,← Matrix.mul_assoc,← Matrix.mul_assoc,← transpose_mul,Matrix.mul_assoc,
    outer_sum]
  rfl

end Compound
end Paper
end
