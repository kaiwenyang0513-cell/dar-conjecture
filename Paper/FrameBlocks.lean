module

public import Paper.CompatibleGeometry

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Bochner
open Compound
variable {I J : Type*} [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]
    {p : ℕ} {i j k : I} {A B C R : Matrix I I ℝ}

open DeRham
open scoped ContDiff
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Matrix.Norms.Operator MatrixOrder
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x v : X} {f g : X → Y} {u w : Y} {c : X → ℝ} {r : ℝ}

namespace MovingFrame
scoped instance optOrder {L : Type*} [LinearOrder L] : LinearOrder (Option L) :=
  inferInstanceAs (LinearOrder (WithBot L))
variable {z : ℝ × X} {a b : Option I} {M N : Matrix (Option I) (Option I) ℝ}

/-! ## Separating the transverse column from the tangent columns -/

def tangential (M : Matrix (Option I) (Option I) ℝ) : Matrix I I ℝ :=
  M.submatrix some some

def diagonal (R : Matrix I I ℝ) : Matrix (Option I) (Option I) ℝ :=
  Matrix.of fun i j => match i,j with
    | none,none => 1
    | some i, some j => R i j
    | _,_ => 0

omit [LinearOrder I] [Fintype I] in
theorem block_at (M : Matrix (Option I) (Option I) ℝ) (i j : I) :
    tangential M i j = M (some i) (some j) := rfl

section
omit [Fintype I] [LinearOrder I]

@[simp] theorem diag_zero (R : Matrix I I ℝ) : diagonal R none none = 1 := rfl
@[simp] theorem diag_col (R : Matrix I I ℝ) (i : I) : diagonal R (some i) none = 0 := rfl
@[simp] theorem diag_row (R : Matrix I I ℝ) (i : I) : diagonal R none (some i) = 0 := rfl
@[simp] theorem diag_tail (R : Matrix I I ℝ) (i j : I) : diagonal R (some i) (some j) = R i j := rfl

theorem diagonal_transpose (h : Rᵀ = R) : (diagonal R)ᵀ = diagonal R := by
  ext i j
  cases i <;> cases j <;> simp [show ∀ i j, R j i = R i j from fun i j => congrFun (congrFun h i) j]

end

omit [LinearOrder I] in
theorem diag_right (M : Matrix (Option I) (Option I) ℝ) (R : Matrix I I ℝ) (j : Option I) :
    (M * diagonal R) j none = M j none := by
  simp [Matrix.mul_apply,Fintype.sum_option]

omit [LinearOrder I] in
theorem diag_left (M : Matrix (Option I) (Option I) ℝ) (R : Matrix I I ℝ) (j : Option I) :
    (diagonal R * M) none j = M none j := by
  simp [Matrix.mul_apply,Fintype.sum_option]

omit [LinearOrder I] in
theorem tail_right (M : Matrix (Option I) (Option I) ℝ) (R : Matrix I I ℝ) (i j : I) :
    (M * diagonal R) (some i) (some j) = (tangential M * R) i j := by
  simp [Matrix.mul_apply,Fintype.sum_option,block_at]

omit [LinearOrder I] in
theorem tail_left (M : Matrix (Option I) (Option I) ℝ) (R : Matrix I I ℝ) (i j : I) :
    (diagonal R * M) (some i) (some j) = (R * tangential M) i j := by
  simp [Matrix.mul_apply,Fintype.sum_option,block_at]

theorem det_diagonal (R : Matrix I I ℝ) : (diagonal R).det = R.det := by
  let e : I ⊕ Unit ≃ Option I := (Equiv.optionEquivSumPUnit I).symm
  have hh : (diagonal R).submatrix e e = Matrix.fromBlocks R 0 0 (1 : Matrix Unit Unit ℝ) := by
    ext i j
    cases i <;> cases j <;> simp [Matrix.submatrix_apply,e]
  rw [← det_submatrix_equiv_self e (diagonal R),hh,det_fromBlocks_zero₂₁,det_one,mul_one]

theorem pair_units (hp : R.PosDef) (h : Mᵀ * N = diagonal R) :
    IsUnit M ∧ IsUnit N := by
  have hs : IsUnit ((Mᵀ * N).det) := by rw [h,det_diagonal];exact isUnit_iff_ne_zero.mpr hp.det_pos.ne'
  rw [det_mul,det_transpose,IsUnit.mul_iff] at hs
  exact ⟨(isUnit_iff_isUnit_det _).mpr hs.1,(isUnit_iff_isUnit_det _).mpr hs.2⟩

omit [LinearOrder I] in
theorem frame_trace (M : Matrix (Option I) (Option I) ℝ) :
    M.trace = M none none + (tangential M).trace := Fintype.sum_option _

end MovingFrame

end Bochner
end Paper
end
