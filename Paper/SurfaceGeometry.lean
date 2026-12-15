module

public import Paper.CoordinateFrames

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

/-! ## The pullback of the defining function and its ambient Hessian -/

theorem pair_velocity (S : Surface X Y I) (z : ℝ × X) (i : Option I)
    (g : Y →L[ℝ] ℝ) :
    ((S.D z)ᵀ *ᵥ (fun a => g (S.b a))) i = g (S.vel i z) := by
  conv_rhs => rw [← S.b.sum_repr' (S.vel i z)]
  rw [map_sum]
  simp only [map_smul,smul_eq_mul,mulVec,dotProduct,Matrix.transpose_apply,D,Matrix.of_apply]

namespace Regular

theorem depth_smooth (h : S.Regular z) : ContDiffAt ℝ ∞ S.depth z :=
  contDiffAt_const.sub (h.smooth.comp z h.position)

theorem depth_rate (h : S.Regular z) (v : ℝ × X) :
    part v S.depth z = -fderiv ℝ S.f (S.q z) (part v S.q z) := by
  have hh := (h.smooth.differentiableAt (by simp)).hasFDerivAt.comp z
    (h.position.differentiableAt (by simp)).hasFDerivAt
  exact congrArg (fun L : (ℝ × X) →L[ℝ] ℝ => L v) (hh.const_sub 1).fderiv

theorem pull (h : S.Regular z) : (S.frame.D z)ᵀ *ᵥ S.frame.N z = S.frame.grad z := by
  ext i
  change ((S.D z)ᵀ *ᵥ (fun a => (-fderiv ℝ S.f (S.q z)) (S.b a))) i =
    part (S.frame.dir i) S.depth z
  rw [S.pair_velocity,dir_eq,h.depth_rate,_root_.neg_apply,vel]

theorem ambient_rate (h : S.Regular z) (v : ℝ × X) :
    part v S.ambient z =
    (fun a => (-(fderiv ℝ (fderiv ℝ S.f) (S.q z) (part v S.q z))) (S.b a)) := by
  have hh := ((h.smooth.fderiv_right (m:=1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt.comp
    z (h.position.differentiableAt (by simp)).hasFDerivAt
  ext i
  have ht := ((hh.clm_apply (hasFDerivAt_const (S.b i) z)).neg).hasLineDerivAt v
  rw [ContinuousLinearMap.comp_zero,zero_add] at ht
  exact ((rate h.gradient_smooth v).eval i).along.unique ht

theorem shape (h : S.Regular z) :
    S.frame.shape z = secondMatrix S.f (S.q z) (fun i => S.vel (some i) z) := by
  ext i j
  rw [MovingFrame.shape,Matrix.of_apply,S.dir_eq]
  change -((S.D z)ᵀ *ᵥ part (S.dir (some j)) S.ambient z) (some i) = _
  rw [h.ambient_rate,S.pair_velocity,_root_.neg_apply,neg_neg]
  rfl

theorem frames (h : S.Regular z) : S.frame.Regular z := by
  refine ⟨h.normal_smooth,h.position_smooth,h.depth_smooth,h.gradient_smooth,h.dual,
    ?_,h.fixed,h.radial,h.commute,h.acceleration,h.holonomic,h.pull,?_⟩
  · rw [S.metric_eq]
    exact h.positive
  rw [h.shape]
  exact second_psd h.convex h.smooth _

end Regular

theorem metric_valid (h : ∀ᶠ y in 𝓝 z, S.Regular y) : S.frame.model.Valid z :=
  MovingFrame.Good.valid (h.mono fun _ hy => hy.frames)

end Surface

end Bochner
end Paper
end
