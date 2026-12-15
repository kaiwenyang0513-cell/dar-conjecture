module

public import Paper.NormalSweep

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

/-! ## The normal label is smooth and the gradient factors through it -/

omit [FiniteDimensional ℝ X] in
theorem mass_pos (hz : z ∈ N.normalSlab K L T) : 0 < N.mass K L z :=
  (h.pair.frames (z:=z) (Ioo_subset_Icc_self (h.interval hz)) (h.gap_at hz)).here.pos

omit [FiniteDimensional ℝ X] in
theorem metric_pos (hz : z ∈ N.normalSlab K L T) : ((N.chart K L).R z).PosDef := by
  rw [h.pair.metric (h.gap_at hz)]
  exact (h.pair.interpolate_pos N (Ioo_subset_Icc_self (h.interval hz))).smul
    (inv_pos.mpr (h.gap_at hz))

theorem rank (hz : z ∈ N.normalSlab K L T) :
    Function.Injective (fderiv ℝ (N.position K L) z) := by
  have hm := h.mass_pos hz
  rw [← N.motion_det,abs_pos,ContinuousLinearMap.det,Ne,LinearMap.det_eq_zero_iff_ker_ne_bot,
    not_not,LinearMap.ker_eq_bot] at hm
  exact fun a b he => hm (congrArg N.toAmbient.symm he)

theorem smooth (hy : y ∈ Sweep.region K L T) : ContDiffAt ℝ ∞ (N.tagged K L) y := by
  have hz := h.records hy
  have hh := inverse_local (h.pair.position_smooth N).contDiffAt (by simp) (h.rank hz)
    N.toAmbient.toLinearEquiv.finrank_eq
    (g:=N.tagged K L) (eventually_of_mem (h.opened.mem_nhds hz) fun _ => h.inverse)
  rw [h.recovers hy] at hh
  exact hh.1

theorem label_smooth (hy : y ∈ Sweep.region K L T) : ContDiffAt ℝ ∞ (N.label K L) y :=
  (h.smooth hy).snd

theorem position_label (hz : z ∈ N.normalSlab K L T) :
    (fderiv ℝ (N.label K L) (N.position K L z)).comp (fderiv ℝ (N.position K L) z) =
      ContinuousLinearMap.snd ℝ ℝ X := by
  have he : N.label K L ∘ N.position K L =ᶠ[𝓝 z] Prod.snd :=
    eventually_of_mem (h.opened.mem_nhds hz) (fun _ hw => congrArg Prod.snd (h.inverse hw))
  have hd := ((h.label_smooth (h.into hz)).differentiableAt (by simp)).hasFDerivAt.comp z
    ((h.pair.position_smooth N).differentiable (by simp) z).hasFDerivAt
  exact hd.unique (hasFDerivAt_snd.congr_of_eventuallyEq he)

theorem factor (hy : y ∈ Sweep.region K L T) :
    fderiv ℝ (Sweep.gradient K L) y =
    (fderiv ℝ (N.scaled K L) (N.label K L y)).comp (fderiv ℝ (N.label K L) y) := by
  have hg : 0 < gap K L (N.u (N.label K L y)) := by rw [h.decode hy]; exact h.tube.gap_pos hy
  have he : Sweep.gradient K L =ᶠ[𝓝 y] N.scaled K L ∘ N.label K L := by
    filter_upwards [h.tube.opened.mem_nhds hy] with w hw
    rw [Function.comp_apply,scaled,h.decode hw,Sweep.gradient]
  rw [he.fderiv_eq,fderiv_comp y ((h.pair.normal_smooth hg).differentiableAt (by simp))
    ((h.label_smooth hy).differentiableAt (by simp))]

end Front

end NormalChart
end Paper
end
