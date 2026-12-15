module

public import Paper.NormalFrames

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

/-! ## Differentiating the paired frames -/

theorem Regular.time_H (h : G.Regular z) : G.H none z = 0 := by
  rw [H,h.fixed,Matrix.mul_zero]

theorem Regular.time_T (h : G.Regular z) (a : Option I) : G.T none z a none = 0 := by
  simp [T,Matrix.mul_apply,h.affine]

theorem Regular.T_column (h : G.Regular z) (i : I) (a : Option I) :
    G.T (some i) z a none = G.T none z a (some i) := by
  simp only [T,Matrix.mul_apply,h.holonomic (some i) none]

theorem Regular.H_column (h : G.Regular z) (i : I) (a : Option I) :
    G.H (some i) z a none = (1 : Matrix (Option I) (Option I) ℝ) a (some i) := by
  rw [H,Matrix.mul_apply]
  simp_rw [h.radial i]
  rw [← Matrix.mul_apply,unit_left h.bases.1]

theorem Regular.gamma (h : G.Regular z) : TorsionFree (fun i => G.Γ i z) := by
  intro i j k
  simp only [Γ,block_at,H,Matrix.mul_apply,h.commute i k]

theorem Regular.xi (h : G.Regular z) : TorsionFree (fun i => G.Ξ i z) := by
  intro i j k
  simp only [Ξ,block_at,T,Matrix.mul_apply,h.holonomic (some i) (some k)]

theorem Regular.pair (h : G.Regular z) (a : Option I) :
    Rate z (G.dir a) (fun x => (G.U x)ᵀ * G.D x)
      ((G.H a z)ᵀ * diagonal (G.metric z) + diagonal (G.metric z) * G.T a z) := by
  have ht := (logarithmic h.normal h.bases.1 (G.dir a)).transpose.matmul
    (logarithmic h.position h.bases.2 (G.dir a))
  rw [Matrix.transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (G.U z)ᵀ,h.duality] at ht
  exact ht

theorem Regular.metric_rate (h : G.Regular z) (a : Option I) :
    part (G.dir a) G.metric z =
      (tangential (G.H a z))ᵀ * G.metric z + G.metric z * tangential (G.T a z) := by
  refine (rate_block (h.pair a)).eq.trans ?_
  ext i j
  rw [block_at,Matrix.add_apply,tail_left,tail_right]
  rfl

theorem Good.row (g : G.Good z) (i j : I) :
    G.H (some i) z none (some j) = -(G.A z) j i := by
  have h := g.here
  have hg := (h.pair (some i)).entry (some j) none
  have he : (fun _ => (0:ℝ)) =ᶠ[𝓝 z] fun y => ((G.U y)ᵀ * G.D y) (some j) none :=
    g.mono fun y hy => by simp only [hy.duality,diag_col]
  have hh := (hg.congr he).along.unique (hasDerivAt_const _ _)
  rw [Matrix.add_apply,diag_right,Matrix.transpose_apply,Matrix.mul_apply,Fintype.sum_option] at hh
  simp only [diag_col,zero_mul,zero_add,diag_tail,h.T_column] at hh
  rw [A,h.metric_rate,h.time_H,show tangential (0 : Matrix (Option I) (Option I) ℝ) = 0
      from rfl,transpose_zero,Matrix.zero_mul,zero_add,Matrix.mul_apply]
  exact eq_neg_of_add_eq_zero_left hh

theorem Regular.mass_rate (h : G.Regular z) (a : Option I) :
    Rate z (G.dir a) G.mass (G.mass z * (G.T a z).trace) :=
  (logarithmic h.position h.bases.2 (G.dir a)).det.abs_log
    ((Matrix.isUnit_iff_isUnit_det _).mp h.bases.2).ne_zero

end MovingFrame

end Bochner
end Paper
end
