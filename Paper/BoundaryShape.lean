module

public import Paper.NormalMotion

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

/-! ## Covariant derivative of the normal to a level hypersurface -/

def normalField (G : MovingFrame X I) (z : ℝ × X) :=
  G.B z *ᵥ tangent (G.grad z)

theorem Regular.shape_term (h : G.Regular z) (i j : I) :
    ((G.U z)⁻¹ *ᵥ part (G.dir (some i)) G.N z) (some j) = -(G.B z * G.shape z) j i := by
  rw [h.factor,← Matrix.mulVec_mulVec]
  change tangent (diagonal (G.B z) *ᵥ (G.D z)ᵀ *ᵥ part (G.dir (some i)) G.N z) j = _
  rw [diagonal_vector,Matrix.mul_apply]
  rw [mulVec,dotProduct]
  simp only [shape,Matrix.of_apply,mul_neg,Finset.sum_neg_distrib,neg_neg,tangent]

theorem Regular.connection_term (h : G.Regular z) (i j : I) :
    (G.H (some i) z *ᵥ G.coefficients z) (some j) =
      (1 : Matrix I I ℝ) j i * G.grad z none + (G.Γ i z *ᵥ G.normalField z) j := by
  rw [normalField,← h.vector,mulVec,dotProduct,Fintype.sum_option,h.H_column,h.scalar]
  simp only [Matrix.one_apply,Option.some.injEq,Γ,mulVec,dotProduct,block_at,tangent]

theorem Good.normal_derivative (g : G.Good z) (i j : I) :
    (part (G.dir (some i)) G.normalField z + G.Γ i z *ᵥ G.normalField z) j =
      -(G.B z * G.shape z) j i - G.grad z none * (1 : Matrix I I ℝ) j i := by
  have h := g.here
  have hu : G.normalField =ᶠ[𝓝 z] fun y => tangent (G.coefficients y) :=
    g.mono fun y hy => hy.vector.symm
  have hd := h.coeff_rate i
  have he : Rate z (G.dir (some i)) (fun y => tangent (G.coefficients y))
      (tangent (-(G.H (some i) z *ᵥ G.coefficients z) +
        (G.U z)⁻¹ *ᵥ part (G.dir (some i)) G.N z)) :=
    Rate.pi fun k => hd.eval (some k)
  rw [(he.congr hu).eq,Pi.add_apply,tangent,Pi.add_apply,Pi.neg_apply,
    h.connection_term,h.shape_term]
  ring

end MovingFrame

end Bochner
end Paper
end
