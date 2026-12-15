module

public import Paper.JointPull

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

open DeRham
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {f : ℝ → ℝ≥0∞}

/-! ## Closedness of the joint trials and of constant forms pulled back by the gradient -/

omit [MeasurableSpace X] [BorelSpace X] in
theorem closed {α : Smooth X p} (ha : ClosedOn α (N.domain K L T)) :
    Sweep.Closed d (Sweep.region K L T) (N.trial d K L T α) := by
  refine Sweep.closed_pull d N.e.toBasis ha h.tube.opened (g:=N.label K L)
    (fun _ hy => h.label_smooth hy) ?_ (fun _ hy => N.trial_on d α hy)
  intro y hy
  have hz := h.records hy
  exact h.pair.domain_nested N hz.1.2.le h.duration.2 hz.2

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] in
theorem gradient_smooth (hy : y ∈ Sweep.region K L T) :
    ContDiffAt ℝ ∞ (Sweep.gradient K L) y := by
  have hg : 0 < gap K L (N.u (N.label K L y)) := by rw [h.decode hy]; exact h.tube.gap_pos hy
  apply ((h.pair.normal_smooth hg).comp _ (h.label_smooth hy)).congr_of_eventuallyEq
  filter_upwards [h.tube.opened.mem_nhds hy] with w hw
  rw [Function.comp_apply,scaled,h.decode hw,Sweep.gradient]

omit [MeasurableSpace X] [BorelSpace X] in
theorem closed_tensor (v : Idx J p → ℝ) :
    Sweep.Closed d (Sweep.region K L T) (fun y => (tensor d K L p y)ᵀ *ᵥ v) := by
  let α := DeRham.const (Bochner.reconstruct d.toBasis p v)
  have ha : ClosedOn α univ := by
    intro y _
    unfold α
    rw [DeRham.exterior_const]
    rfl
  apply Sweep.closed_pull d d.toBasis ha h.tube.opened (g:=Sweep.gradient K L)
    (fun _ hy => h.gradient_smooth hy) (fun _ _ => mem_univ _)
  intro y _
  change _ = pullVector d.toBasis d.toBasis _ (Bochner.coefficients d.toBasis p
    (Bochner.reconstruct d.toBasis p v))
  rw [Bochner.coefficients_reconstruct]
  rfl

end Front

end NormalChart
end Paper
end
