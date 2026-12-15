module

public import Paper.LinePropagation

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

/-! ## Selecting the least Euclidean norm solution of a singular linear system -/

def Least (A : Matrix I I ℝ) (v w : I → ℝ) :=
  A *ᵥ w = v ∧ ∀ u, A *ᵥ u = v → w ⬝ᵥ (w-u) ≤ 0

theorem Least.unique {u v' : I → ℝ} (h : Least A v w) (h' : Least B v' u)
    (hw : B *ᵥ w = v') (hu : A *ᵥ u = v) : w = u := by
  have h₁ := h.2 _ hu
  have h₂ := h'.2 _ hw
  rw [← neg_sub w u,dotProduct_neg] at h₂
  rw [← sub_eq_zero,← dotProduct_self_eq_zero]
  refine le_antisymm ?_ (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  rw [sub_dotProduct]
  linarith

variable [DecidableEq I]

def regularSolve (A : Matrix I I ℝ) (v : I → ℝ) (n : ℕ) :=
  (A + Blur.radius n • 1)⁻¹ *ᵥ v

def leastSolve (A : Matrix I I ℝ) (v : I → ℝ) (i : I) :=
  limsup (fun n => regularSolve A v n i) atTop

theorem regular_eq (h : A.PosSemidef) (v : I → ℝ) (n : ℕ) :
    A *ᵥ regularSolve A v n + Blur.radius n • regularSolve A v n = v := by
  have hh : (A+Blur.radius n • (1 : Matrix I I ℝ)).PosDef := by
    rw [add_comm]
    exact (PosDef.one.smul (Blur.positive n)).add_posSemidef h
  have he := cancel_inv_vec hh.isUnit v
  rw [add_mulVec,smul_mulVec,one_mulVec] at he
  exact he

theorem regular_min (h : A.PosSemidef) (hw : A *ᵥ w = v) (n : ℕ) :
    regularSolve A v n ⬝ᵥ (regularSolve A v n-w) ≤ 0 := by
  let u := regularSolve A v n
  have hh := eval_nonneg h (u-w)
  have hs : A *ᵥ u - A *ᵥ w = - (Blur.radius n • u) := by
    rw [hw,← sub_eq_zero]
    have he : A *ᵥ u + Blur.radius n • u = v := regular_eq h v n
    rw [← he]
    abel
  rw [eval,mulVec_sub,hs,dotProduct_neg,dotProduct_smul,smul_eq_mul,
    dotProduct_comm (u-w)] at hh
  exact nonpos_of_mul_nonpos_right (neg_nonneg.mp hh) (Blur.positive n)

theorem regular_bound (h : A.PosSemidef) (hw : A *ᵥ w = v) (n : ℕ) :
    ‖regularSolve A v n‖ ≤ Real.sqrt (w ⬝ᵥ w) := by
  let u := regularSolve A v n
  have h₁ := regular_min h hw n
  rw [dotProduct_sub] at h₁
  have h₂ : 0 ≤ (u-w) ⬝ᵥ (u-w) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm w u] at h₂
  exact (sup_norm_le u).trans (Real.sqrt_le_sqrt (by unfold u at *; linarith))

end Compound
end Paper
end
