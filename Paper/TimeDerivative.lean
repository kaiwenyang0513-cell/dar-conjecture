module

public import Paper.GradientBounds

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

open Equality Sections.Windows
namespace Sweep
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {K L D : Set Y} {a b c d s t r T M : ℝ} {u v w x y z : Y}
    {P Z : ℕ → Set Y} {q : ℕ → Y} {τ : ℕ → ℝ}

variable [Nontrivial Y]
open scoped NNReal
namespace Control
variable (h : Control K L T a c M)
include h

/-! ## The joint graph is continuously differentiable with Lipschitz gradient -/

theorem remainder_bound (hx : x ∈ region K L T) (hy : y ∈ region K L T) :
    |time K L y-time K L x-⟪gradient K L x,y-x⟫| ≤
      ‖gradient K L y-gradient K L x‖*‖y-x‖ := by
  rw [abs_of_nonneg (sub_nonneg.mpr (h.toTube.supports hx hy))]
  apply le_trans _ (real_inner_le_norm _ _)
  have hl := h.toTube.supports hy hx
  rw [← neg_sub y x,inner_neg_right] at hl
  rw [inner_sub_left]
  linarith

theorem derivative (hx : x ∈ region K L T) :
    HasFDerivAt (time K L) (innerSL ℝ (gradient K L x)) x := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have ht := tendsto_iff_norm_sub_tendsto_zero.mp (h.grad_cont hx).tendsto
  filter_upwards [ht.eventually (gt_mem_nhds hε),h.toTube.opened.mem_nhds hx] with y hy hn
  rw [innerSL_apply_apply,Real.norm_eq_abs]
  exact (h.remainder_bound hx hn).trans (mul_le_mul_of_nonneg_right (le_of_lt hy) (norm_nonneg _))

theorem C1 : ContDiffOn ℝ 1 (time K L) (region K L T) := by
  rw [show (1:WithTop ℕ∞) = 0+1 by simp,contDiffOn_succ_iff_fderiv_of_isOpen h.toTube.opened]
  refine ⟨fun _ hx => (h.derivative hx).differentiableAt.differentiableWithinAt,
    fun hf => by simp at hf,?_⟩
  rw [contDiffOn_zero]
  exact ((innerSL ℝ).continuous.comp_continuousOn h.gradient_lip.continuousOn).congr
    (fun x hx => (h.derivative hx).fderiv)

theorem near (hx : x ∈ region K L T) :
    ∀ᶠ z in 𝓝 x, HasFDerivAt (time K L) (innerSL ℝ (gradient K L z)) z :=
  eventually_of_mem (h.toTube.opened.mem_nhds hx) (fun _ => h.derivative)

theorem regular [MeasurableSpace Y] [BorelSpace Y] :
    ∀ᵐ x ∂volume.restrict (region K L T), DifferentiableAt ℝ (gradient K L) x := by
  filter_upwards [ae_restrict_mem h.toTube.opened.measurableSet,
    ae_restrict_of_ae (h.gradient_lip.ae_differentiableWithinAt_of_mem (μ:=volume))] with x hx hh
  exact (hh hx).differentiableAt (h.toTube.opened.mem_nhds hx)

theorem norm_bound (hx : x ∈ region K L T) :
    ‖fderiv ℝ (gradient K L) x‖ ≤ (constantGrad T a c M : ℝ) :=
  norm_fderiv_le_of_lipschitzOn ℝ (h.toTube.opened.mem_nhds hx) h.gradient_lip

end Control
end Sweep
end Paper
end
