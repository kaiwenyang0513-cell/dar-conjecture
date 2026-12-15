module

public import Paper.JointDensity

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

/-! ## Pullback to the joint graph and zero extension -/

open DeRham
variable {J : Type*} [LinearOrder J] [Fintype J] (d : OrthonormalBasis J ℝ Y)

def trial (K L : Set Y) (T : ℝ) (α : Smooth X p) :=
  (Sweep.region K L T).indicator (pullField d.toBasis N.e.toBasis (N.label K L) (N.field α))

theorem trial_on (α : Smooth X p) (hy : y ∈ Sweep.region K L T) :
    N.trial d K L T α y = pullField d.toBasis N.e.toBasis (N.label K L) (N.field α) y :=
  indicator_of_mem hy _

namespace Front
variable {N} (h : N.Front K L T)
include h

theorem trial_meas [MeasurableSpace Y] [BorelSpace Y] (α : Smooth X p) :
    Measurable (N.trial d K L T α) := by
  classical
  rw [trial,← piecewise_eq_indicator]
  refine ContinuousOn.measurable_piecewise ?_ continuousOn_const h.tube.opened.measurableSet
  intro y hy
  have hd := h.label_smooth hy
  exact ((continuous_pullVector d.toBasis N.e.toBasis).continuousAt.comp
    ((hd.continuousAt_fderiv (by simp)).prodMk
      ((N.field_continuous α).continuousAt.comp hd.continuousAt))).continuousWithinAt

theorem trial_density (hz : z ∈ N.normalSlab K L T) (α : Smooth X p) :
    ENNReal.ofReal (N.jac (fderiv ℝ (N.position K L) z)) *
      expense d K L (N.trial d K L T α) (N.position K L z) =
    ENNReal.ofReal (N.energyDensity K L z.1 α z.2) := by
  rw [N.jac_eq,N.motion_det,expense,N.trial_on d α (h.into hz),pullField,h.label_eq hz,
    tensor,h.cost_eq d hz,← ENNReal.ofReal_mul (h.mass_pos hz).le]
  rfl

end Front

end NormalChart
end Paper
end
