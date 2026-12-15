module

public import Paper.MeanSquareDensity

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Blur
open Quadratic Bochner Metric ContinuousLinearMap
open scoped Convolution ContDiff
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {f g : X → Y} {x v : X} {r : ℝ} {n : ℕ} {K U : Set X}

variable [HasContDiffBump X]

/-! ## Differentiating a smoothed field -/

omit [CompleteSpace Y] in
theorem mix_integrable (hf : MemLp f 2 μ) (n : ℕ) (x : X) :
    Integrable (fun z => mollifier μ n z • f (x-z)) μ :=
  (compact μ n).convolutionExists_left (lsmul ℝ ℝ) (smooth μ n).continuous
    (hf.locallyIntegrable (by norm_num)) x

omit [CompleteSpace Y] in
theorem derivative_integrable (hf : MemLp f 2 μ) (n : ℕ) (x v : X) :
    Integrable (fun z => part v (mollifier μ n) z • f (x-z)) μ :=
  ((compact μ n).fderiv_apply ℝ v).convolutionExists_left (lsmul ℝ ℝ)
    ((smooth μ n).continuous_fderiv (by simp) |>.clm_apply continuous_const)
    (hf.locallyIntegrable (by norm_num)) x

omit [CompleteSpace Y] in
theorem derivative (hf : MemLp f 2 μ) (n : ℕ) (x v : X) :
    part v (mix μ n f) x = ∫ z, part v (mollifier μ n) z • f (x-z) ∂μ := by
  have hi := hf.locallyIntegrable (by norm_num)
  have hd := (compact μ n).hasFDerivAt_convolution_left (lsmul ℝ ℝ)
    ((smooth μ n).of_le (by simp)) hi x
  have he := ((compact μ n).fderiv ℝ).convolutionExists_left ((lsmul ℝ ℝ).precompL X)
    ((smooth μ n).continuous_fderiv (by simp)) hi
  rw [part,mix,hd.fderiv,convolution_def,ContinuousLinearMap.integral_apply (he x)]
  rfl

omit [CompleteSpace Y] in
theorem derivative_right (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (μ : Measure X) [μ.IsAddHaarMeasure] (n : ℕ) (v : X) :
    part v (mix μ n f) = mix μ n (part v f) := by
  have hi := (smooth μ n).continuous.locallyIntegrable (μ:=μ)
  have hd := hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hi (hf.of_le (by simp))
  funext x
  rw [part,mix,(hd x).fderiv,convolution_precompR_apply (lsmul ℝ ℝ) hi (hc.fderiv ℝ)
    (hf.continuous_fderiv (by simp))]
  rfl

omit [CompleteSpace Y] in
theorem derivative_swap (hf : MemLp f 2 μ) (n : ℕ) (x v : X) :
    part v (mix μ n f) x = ∫ z, part v (mollifier μ n) (x-z) • f z ∂μ := by
  rw [derivative hf,← integral_sub_left_eq_self
    (fun z => part v (mollifier μ n) z • f (x-z)) μ x]
  simp only [sub_sub_cancel]

theorem through (hf : MemLp f 2 μ) (n : ℕ) (T : Y →L[ℝ] Z) (x : X) :
    T (mix μ n f x) = mix μ n (fun y => T (f y)) x := by
  rw [formula,← T.integral_comp_comm (mix_integrable hf n x),formula]
  simp only [map_smul]

end Blur
end Paper
end
