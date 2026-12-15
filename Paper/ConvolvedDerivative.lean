module

public import Paper.DifferentialMinor
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped Pointwise RealInnerProductSpace ContDiff NNReal
noncomputable section
namespace Paper
namespace Minors

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    {n m : ℕ} {f g ψ : X → ℝ} {x v w : X} {C : ℝ≥0}

open ContinuousLinearMap
open scoped Convolution

/-! ## Passing one derivative through a smooth kernel

A translation and reflection let us apply integration by parts for
Lipschitz functions against a smooth compactly supported kernel. -/

theorem reflected (hf : LipschitzWith C f) (x v : X) :
    ∀ᵐ t ∂μ, lineDeriv ℝ (fun z => f (x-z)) t (-v) = dir f v (x-t) := by
  have h := hf.ae_differentiableAt (μ:=μ)
  have hp := μ.measurePreserving_sub_left x
  rw [← hp.map_eq] at h
  filter_upwards [ae_of_ae_map hp.measurable.aemeasurable h] with t ht
  have hh : HasFDerivAt (fun z => x-z) (-(ContinuousLinearMap.id ℝ X)) t :=
    (hasFDerivAt_id t).const_sub x
  have he := ht.hasFDerivAt.comp _ hh
  simpa only [dir,Function.comp_def,comp_apply,neg_apply,id_apply,neg_neg] using
    (he.hasLineDerivAt (-v)).lineDeriv

theorem shift_derivative (hf : LipschitzWith C f) (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (x v : X) :
    (∫ t, dir g v t * f (x-t) ∂μ) = ∫ t, g t * dir f v (x-t) ∂μ := by
  have hl : LipschitzWith C (fun t => f (x-t)) := by
    apply LipschitzWith.of_dist_le_mul
    intro t y
    simpa only [dist_sub_left] using hf.dist_le_mul (x-t) (x-y)
  obtain ⟨M,hm⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hg one_ne_zero
  have hh := hl.integral_lineDeriv_mul_eq (μ:=μ) hm hc (-v)
  rw [neg_neg] at hh
  simp_rw [(hg.differentiable one_ne_zero).differentiableAt.lineDeriv_eq_fderiv] at hh
  refine hh.symm.trans (integral_congr_ae ?_)
  filter_upwards [reflected (μ:=μ) hf x v] with t ht
  rw [ht,mul_comm]

theorem dir_convolution (hf : LipschitzWith C f) (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (v x : X) :
    dir (g ⋆[lsmul ℝ ℝ, μ] f) v x = (g ⋆[lsmul ℝ ℝ, μ] dir f v) x := by
  have hi := hf.continuous.locallyIntegrable (μ:=μ)
  have hd := hc.hasFDerivAt_convolution_left (lsmul ℝ ℝ) hg hi x
  have he := (hc.fderiv ℝ).convolutionExists_left ((lsmul ℝ ℝ).precompL X)
    (hg.continuous_fderiv one_ne_zero) hi
  rw [dir,hd.fderiv,convolution_def,ContinuousLinearMap.integral_apply (he x),
    convolution_def]
  exact shift_derivative hf hg hc x v

end Minors
end Paper
end
