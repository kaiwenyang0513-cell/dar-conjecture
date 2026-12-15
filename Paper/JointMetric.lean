module

public import Paper.NormalPairing

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

open ConvexVol.Radial Metric SupportSets CutFamily
open scoped ContDiff
open Sections Sections.SmoothBody Matrix Module
open scoped Matrix.Norms.Operator MatrixOrder
namespace NormalChart
variable {X Y I : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [LinearOrder I] [Fintype I]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] {K L D : Set Y} {i j : I} {x v : X}
    {s t r : ℝ} {z : ℝ × X} {u w : Y}
variable {N : NormalChart X Y I}

open WithLp
variable {R : NormalChart X Y I} {a b c : ℝ} {p : ℕ} {A U : Set X} {y : Y}

variable (N : NormalChart X Y I)

variable [Nontrivial Y]

open Equality Compound Sweep
variable {T M : ℝ}

namespace Front
variable {N} (h : N.Front K L T)
include h

variable {J : Type*} [LinearOrder J] [Fintype J] (d : OrthonormalBasis J ℝ Y)

/-! ## The factorization of the joint Hessian in normal coordinates -/

omit [FiniteDimensional ℝ X] in
theorem label_eq (hz : z ∈ N.normalSlab K L T) :
    N.label K L (N.position K L z) = z.2 := congrArg Prod.snd (h.inverse hz)

theorem pull_metric (hz : z ∈ N.normalSlab K L T) :
    Coef.mat d (fderiv ℝ (Sweep.gradient K L) (N.position K L z)) =
      (coord d.toBasis N.e.toBasis (fderiv ℝ (N.label K L) (N.position K L z)))ᵀ *
      (N.chart K L).R z * coord d.toBasis N.e.toBasis
        (fderiv ℝ (N.label K L) (N.position K L z)) := by
  change coord d.toBasis d.toBasis _ = _
  rw [h.factor (h.into hz),h.label_eq hz,coord_comp _ N.e.toBasis,h.matrix d hz]

theorem label_unit (hz : z ∈ N.normalSlab K L T) :
    coord d.toBasis N.e.toBasis (fderiv ℝ (N.label K L) (N.position K L z)) *
      coord N.e.toBasis d.toBasis
        ((fderiv ℝ (N.position K L) z).comp (ContinuousLinearMap.inr ℝ ℝ X)) = 1 := by
  rw [← coord_comp,← ContinuousLinearMap.comp_assoc,h.position_label hz]
  exact coord_id _

theorem cost_eq (hz : z ∈ N.normalSlab K L T) (v : Idx I p → ℝ) :
    cost (lift p (Coef.mat d (fderiv ℝ (Sweep.gradient K L) (N.position K L z))))
      (pullVector d.toBasis N.e.toBasis (fderiv ℝ (N.label K L) (N.position K L z)) v) =
      ENNReal.ofReal (Compound.energy ((N.chart K L).R z)⁻¹ v) := by
  rw [h.pull_metric d hz,pullVector,← cost_lift (h.metric_pos hz),← Compound.transpose]
  exact cost_coordinate (h.label_unit d hz) _ _

end Front

end NormalChart
end Paper
end
