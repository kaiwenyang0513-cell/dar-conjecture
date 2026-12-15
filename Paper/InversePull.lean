module

public import Paper.FiberHessian
public import Paper.LiftOrder

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Compound

open scoped MatrixOrder

variable {I J : Type*} [Fintype I] [Fintype J] {A B : Matrix I I ℝ}

/-! ## Restriction and surjective pullback of inverse quadratic forms -/

variable {H : Matrix I J ℝ} {R : Matrix J I ℝ} {z : I → ℝ} {c : ℝ}

theorem Bound.pull (h : Bound A z c) (H : Matrix I J ℝ) :
    Bound (Hᵀ * A * H) (Hᵀ *ᵥ z) c := by
  intro v
  rw [eval_congr,mulVec_transpose,← dotProduct_mulVec]
  exact h _

theorem bound_pull_iff [DecidableEq I] (hh : H*R = 1) :
    Bound (Hᵀ * A * H) (Hᵀ *ᵥ z) c ↔ Bound A z c := by
  refine ⟨fun h => ?_,fun h => h.pull H⟩
  have h' := h.pull R
  rwa [mulVec_mulVec,← transpose_mul,hh,transpose_one,one_mulVec,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,← transpose_mul,hh,transpose_one,Matrix.one_mul,
    Matrix.mul_assoc,hh,Matrix.mul_one] at h'

theorem Bound.enlarge (h : Bound A z c) (he : A ≤ B) : Bound B z c := by
  intro v
  exact (sub_le_sub_left (eval_mono he v) _).trans (h v)

theorem Bound.shift (h : Bound A z c) (ha : A.IsHermitian) (d : I → ℝ) :
    Bound A (z - A *ᵥ d) (c - 2*(z ⬝ᵥ d) + eval A d) := by
  intro v
  have hx := h (v+d)
  simp only [eval,mulVec_add,dotProduct_add,add_dotProduct] at hx
  rw [eval,eval,sub_dotProduct,dotProduct_comm (A *ᵥ d)]
  rw [swap ha d v,dotProduct_comm (A *ᵥ d) v] at hx
  linarith only [hx]

end Compound
end Paper
end
