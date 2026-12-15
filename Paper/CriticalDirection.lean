module

public import Paper.SmoothParametrization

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
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

open scoped Matrix.Norms.Operator MatrixOrder
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x v : X} {f g : X → Y} {u w : Y} {c : X → ℝ} {r : ℝ}

namespace Surface
open scoped RealInnerProductSpace MovingFrame
variable {z : ℝ × X} {a b : Option I} {t : ℝ} {K : Set X} {L : Set ℝ}
variable {S : Surface X Y I}

/-! ## At a critical point the level normal is parallel to the support normal -/

theorem critical (h : S.Regular z)
    (he : ∀ v : X, fderiv ℝ S.depth z (0,v) = 0) :
    ∃ r : ℝ, ∀ w, fderiv ℝ S.f (S.q z) w = r * ⟪S.y z.2,w⟫ := by
  let F := S.frame
  have hg : MovingFrame.tangent (F.grad z) = 0 := funext fun i => he (S.e i)
  have hu : MovingFrame.tangent (F.coefficients z) = 0 := by
    rw [show F = S.frame from rfl,h.frames.vector]
    change F.B z *ᵥ MovingFrame.tangent (F.grad z) = 0
    rw [hg,Matrix.mulVec_zero]
  have hz (i : I) : F.coefficients z (some i) = 0 := congrFun hu i
  have hh : F.U z *ᵥ F.coefficients z = F.N z := by
    rw [MovingFrame.coefficients,Matrix.mulVec_mulVec,unit_right h.frames.bases.1,Matrix.one_mulVec]
  let r := -F.coefficients z none
  have hb (a : Option I) :
      fderiv ℝ S.f (S.q z) (S.b a) = r * ⟪S.y z.2,S.b a⟫ := by
    have ht := congrFun hh a
    rw [mulVec,dotProduct,Fintype.sum_option] at ht
    simp only [hz,mul_zero,Finset.sum_const_zero,add_zero] at ht
    change ⟪S.b a,S.y z.2⟫ * F.coefficients z none =
      -fderiv ℝ S.f (S.q z) (S.b a) at ht
    rw [real_inner_comm]
    unfold r
    linarith
  refine ⟨r,fun w => ?_⟩
  conv_lhs => rw [← S.b.sum_repr' w]
  simp only [map_sum,map_smul,smul_eq_mul,hb]
  rw [← S.b.sum_inner_mul_inner (S.y z.2) w,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end Surface

end Bochner
end Paper
end
