module

public import Paper.FrameMetric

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

/-! ## Commuting two derivatives of the normal frame -/

theorem Good.symm_A (g : G.Good z) : (G.A z)ᵀ = G.A z := g.derivative_symm none

theorem Good.product (g : G.Good z) (i j : I) :
    tangential (G.H (some i) z * G.H (some j) z) =
      G.Γ i z * G.Γ j z - vecMulVec (Pi.single i 1) (G.A z j) := by
  ext k m
  have hh : G.A z m j = G.A z j m := congrFun (congrFun g.symm_A j) m
  have he : (1 : Matrix (Option I) (Option I) ℝ) (some k) (some i) =
      (Pi.single i 1 : I → ℝ) k := by simp [Matrix.one_apply,Pi.single_apply]
  rw [block_at,Matrix.mul_apply,Fintype.sum_option,g.here.H_column,he,g.row,hh,
    Matrix.sub_apply,vecMulVec_apply,Matrix.mul_apply]
  simp only [Γ,block_at,mul_neg]
  abel

theorem Regular.gamma_smooth (h : G.Regular z) (i : I) : ContDiffAt ℝ ∞ (G.Γ i) z :=
  (rate_block (rate (h.formH (some i)) 0)).smooth

theorem Good.gauss (g : G.Good z) (i j : I) :
    part (G.dir (some i)) (G.Γ j) z - part (G.dir (some j)) (G.Γ i) z +
      G.Γ i z * G.Γ j z - G.Γ j z * G.Γ i z = Bochner.gauss (G.A z) i j := by
  have hi := g.here
  have hh := curvature_identity hi.normal hi.bases.1 (G.dir (some i)) (G.dir (some j))
  change part _ (G.H (some j)) z - part _ (G.H (some i)) z =
      G.H (some j) z * G.H (some i) z - G.H (some i) z * G.H (some j) z at hh
  have he (i j : I) : part (G.dir (some i)) (G.Γ j) z =
      tangential (part (G.dir (some i)) (G.H (some j)) z) :=
    (rate_block (rate (hi.formH _) _)).eq
  have hsub (M N : Matrix (Option I) (Option I) ℝ) :
      tangential (M-N) = tangential M - tangential N := rfl
  rw [he,he,← hsub,hh,hsub,g.product,g.product,Bochner.gauss]
  abel

theorem Good.torsion (g : G.Good z) : TorsionFree (fun i => G.Δ i z) := by
  intro i j k
  simp only [Δ,Matrix.sub_apply,g.here.xi i j k,g.here.gamma i j k]

theorem Regular.time_B (h : G.Regular z) :
    part (G.dir none) G.B z = -(G.B z * G.A z * G.B z) :=
  ((rate h.R (G.dir none)).inverse h.positive.isUnit).eq

end MovingFrame

end Bochner
end Paper
end
