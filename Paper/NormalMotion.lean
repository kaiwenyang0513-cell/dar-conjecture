module

public import Paper.FrameCurvature

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Bochner
open Compound
variable {I J : Type*} [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]
    {p : ℕ} {i j k : I}

open DeRham
open scoped ContDiff
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Matrix.Norms.Operator MatrixOrder
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x v : X} {f g : X → Y} {u w : Y} {c : X → ℝ} {r : ℝ}

namespace MovingFrame
variable {z : ℝ × X} {a b : Option I} {M N : Matrix (Option I) (Option I) ℝ}
variable {G : MovingFrame X I}

/-! ## Expansion of the ambient gradient in the normal frame -/

def coefficients (G : MovingFrame X I) (z : ℝ × X) := (G.U z)⁻¹ *ᵥ G.N z

def tangent (w : Option I → ℝ) (i : I) := w (some i)

omit [LinearOrder I] in
theorem diagonal_scalar (R : Matrix I I ℝ) (w : Option I → ℝ) :
    (diagonal R *ᵥ w) none = w none := by
  simp [mulVec,dotProduct,Fintype.sum_option]

omit [LinearOrder I] in
theorem diagonal_vector (R : Matrix I I ℝ) (w : Option I → ℝ) :
    tangent (diagonal R *ᵥ w) = R *ᵥ tangent w := by
  ext i
  simp [tangent,mulVec,dotProduct,Fintype.sum_option]

theorem Regular.factor (h : G.Regular z) :
    (G.U z)⁻¹ = diagonal (G.B z) * (G.D z)ᵀ := by
  have hh : (G.D z)ᵀ * G.U z = diagonal (G.metric z) := by
    rw [← Matrix.transpose_transpose (G.U z)]
    conv_lhs => rw [← Matrix.transpose_mul]
    rw [h.duality,diagonal_transpose h.positive.isHermitian.isSymm.eq]
  have hi : diagonal (G.B z) * diagonal (G.metric z) = 1 := by
    ext i j
    cases i with
    | none =>
      rw [diag_left]
      cases j <;> simp
    | some i =>
      cases j with
      | none => rw [diag_right,diag_col,Matrix.one_apply_ne (by simp)]
      | some j =>
        rw [tail_right,show tangential (diagonal (G.B z)) = G.B z from rfl,h.left]
        simp [Matrix.one_apply]
  calc
    _ = (diagonal (G.B z) * ((G.D z)ᵀ * G.U z)) * (G.U z)⁻¹ :=
      by rw [hh,hi,Matrix.one_mul]
    _ = _ := by rw [← Matrix.mul_assoc,Matrix.mul_assoc,unit_right h.bases.1,Matrix.mul_one]

theorem Regular.coefficients (h : G.Regular z) :
    G.coefficients z = diagonal (G.B z) *ᵥ G.grad z := by
  rw [MovingFrame.coefficients,h.factor,← mulVec_mulVec,h.pull]

theorem Regular.scalar (h : G.Regular z) : G.coefficients z none = G.grad z none := by
  rw [h.coefficients,diagonal_scalar]

theorem Regular.vector (h : G.Regular z) :
    tangent (G.coefficients z) = G.B z *ᵥ tangent (G.grad z) := by
  rw [h.coefficients,diagonal_vector]

theorem Regular.coeff_rate (h : G.Regular z) (i : I) :
    Rate z (G.dir (some i)) G.coefficients
      (-(G.H (some i) z *ᵥ G.coefficients z) +
        (G.U z)⁻¹ *ᵥ part (G.dir (some i)) G.N z) := by
  have ht := ((rate h.normal (G.dir (some i))).inverse h.bases.1).matvec
    (rate h.gradient (G.dir (some i)))
  rw [Matrix.neg_mulVec,← Matrix.mulVec_mulVec] at ht
  exact ht

end MovingFrame

end Bochner
end Paper
end
