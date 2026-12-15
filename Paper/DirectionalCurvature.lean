module

public import Paper.FiberSecant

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

variable [Nontrivial Y] {δ ε : ℝ} {q₀ : ℝ → Y}

open Blur Bochner Quadratic
open scoped NNReal
variable [MeasurableSpace Y] [BorelSpace Y] {g f : Y → ℝ} {n : ℕ} {C : ℝ≥0}

/-! ## The nonnegative directional Hessian coefficient -/

def bending (K L : Set Y) (T : ℝ) (v : Y) :=
  (region K L T).indicator fun y => ⟪fderiv ℝ (gradient K L) y v,v⟫

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem bending_at (hy : y ∈ region K L T) (v : Y) :
    bending K L T v y = ⟪fderiv ℝ (gradient K L) y v,v⟫ := indicator_of_mem hy _

namespace Control
variable (h : Control K L T a c M)
include h

theorem bending_nonneg (v : Y) : 0 ≤ᵐ[volume] bending K L T v := by
  filter_upwards [(ae_restrict_iff' h.toTube.opened.measurableSet).mp h.regular] with y hy
  by_cases hm : y ∈ region K L T
  · rw [bending_at hm]; exact h.psd hm (hy hm) _
  rw [bending,indicator_of_notMem hm]
  exact le_rfl

theorem bending_mem (v : Y) : Integrable (bending K L T v) volume := by
  have := h.toTube.finite
  rw [bending,integrable_indicator_iff h.toTube.opened.measurableSet]
  refine Integrable.of_bound ?_ (constantGrad T a c M * ‖v‖ * ‖v‖) ?_
  · have hc : Continuous (fun D : Y →L[ℝ] Y => ⟪D v,v⟫) :=
      (continuous_id.clm_apply continuous_const).inner continuous_const
    exact (hc.measurable.comp (measurable_fderiv ℝ (gradient K L))).aestronglyMeasurable
  filter_upwards [ae_restrict_mem h.toTube.opened.measurableSet] with y hy
  apply (norm_inner_le_norm _ _).trans
  exact mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (h.norm_bound hy) (norm_nonneg _))) (norm_nonneg _)

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem extension (v : Y) :
    ∃ (C : ℝ≥0) (f : Y → ℝ), LipschitzWith C f ∧
      ∀ y ∈ region K L T, f y = ⟪gradient K L y,v⟫ := by
  obtain ⟨f,hf,he⟩ := ((innerSL ℝ v).lipschitzWith.comp_lipschitzOnWith
    h.gradient_lip).extend_real
  refine ⟨_,f,hf,fun y hy => ?_⟩
  rw [← he hy,Function.comp_apply,innerSL_apply_apply,real_inner_comm]

theorem component_deriv (he : ∀ y ∈ region K L T, f y = ⟪gradient K L y,v⟫) :
    ∀ᵐ y ∂volume, y ∈ region K L T → Minors.dir f v y = bending K L T v y := by
  filter_upwards [(ae_restrict_iff' h.toTube.opened.measurableSet).mp h.regular] with y hd hy
  have hf : f =ᶠ[𝓝 y] (innerSL ℝ v) ∘ gradient K L := by
    filter_upwards [h.toTube.opened.mem_nhds hy] with x hx
    rw [he _ hx,Function.comp_apply,innerSL_apply_apply,real_inner_comm]
  rw [Minors.dir,hf.fderiv_eq,fderiv_comp _ (innerSL ℝ v).differentiableAt (hd hy),
    (innerSL ℝ v).fderiv,ContinuousLinearMap.comp_apply,innerSL_apply_apply,bending_at hy,
    real_inner_comm]

end Control

end Sweep
end Paper
end
