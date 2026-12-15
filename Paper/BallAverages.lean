module

public import Paper.DirectionalCurvature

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
namespace Blur
open Bochner Metric ContinuousLinearMap Quadratic
open scoped Convolution NNReal
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] [HasContDiffBump X] {μ : Measure X} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {x v : X} {f g : X → ℝ} {h : X → Y} {n : ℕ} {b c t : ℝ} {U : Set X}

/-! ## Local tests with the normalized smoothing kernels -/

omit [HasContDiffBump X] in
theorem shift_ae {P : X → Prop} (hP : ∀ᵐ z ∂μ, P z) (x : X) :
    ∀ᵐ z ∂μ, P (x-z) := by
  have ht := μ.measurePreserving_sub_left x
  rw [← ht.map_eq] at hP
  exact ae_of_ae_map ht.measurable.aemeasurable hP

omit [CompleteSpace Y] in
theorem mix_local_mem (hh : LocallyIntegrable h μ) (n : ℕ) (x : X) :
    Integrable (fun z => mollifier μ n z • h (x-z)) μ :=
  (compact μ n).convolutionExists_left (lsmul ℝ ℝ) (smooth μ n).continuous hh x

theorem kernel_support (x : X) (n : ℕ) {z : X} (hz : mollifier μ n z ≠ 0) :
    x-z ∈ closedBall x (radius n) := by
  have he := supported μ n (subset_closure (show z ∈ Function.support (mollifier μ n) from hz))
  rw [mem_closedBall,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
  exact mem_closedBall_zero_iff.mp he

theorem mix_congr (he : ∀ᵐ y ∂μ, y ∈ U → f y = g y)
    (hi : closedBall x (radius n) ⊆ U) : mix μ n f x = mix μ n g x := by
  rw [formula,formula]
  apply integral_congr_ae
  filter_upwards [shift_ae he x] with z hz
  by_cases hm : mollifier μ n z = 0
  · rw [hm,zero_smul,zero_smul]
  rw [hz (hi (kernel_support x n hm))]

theorem mix_positive (hp : 0 ≤ᵐ[μ] f) (n : ℕ) (x : X) : 0 ≤ mix μ n f x := by
  rw [formula]
  apply integral_nonneg_of_ae
  filter_upwards [shift_ae hp x] with z hz
  exact mul_nonneg (nonneg _ _ _) hz

theorem nearby_bound (hf : Continuous f) (μ : Measure X) [μ.IsAddHaarMeasure]
    (h : ∀ z : X, ‖z‖ ≤ radius n → |f (x-z)-b| ≤ c) :
    |mix μ n f x - b| ≤ c := by
  have hi := (smooth μ n).continuous.integrable_of_hasCompactSupport (μ:=μ) (compact μ n)
  have he : mix μ n f x - b = ∫ z, mollifier μ n z * (f (x-z)-b) ∂μ := by
    simp only [mul_sub]
    rw [integral_sub (show Integrable (fun z => mollifier μ n z * f (x-z)) μ from
      mix_local_mem hf.locallyIntegrable n x) (hi.mul_const b),
      integral_mul_const,mass_one,one_mul]
    rfl
  rw [he,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.mul_const c) ?_).trans ?_
  · filter_upwards with z
    by_cases hz : mollifier μ n z = 0
    · simp [hz]
    have hu := supported μ n (subset_closure (show z ∈ Function.support (mollifier μ n) from hz))
    rw [mem_closedBall_zero_iff] at hu
    rw [norm_mul,Real.norm_of_nonneg (nonneg μ n z),Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h z hu) (nonneg _ _ _)
  rw [integral_mul_const,mass_one,one_mul]

end Blur
end Paper
end
