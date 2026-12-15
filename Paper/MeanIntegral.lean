module

public import Paper.SmoothedSegment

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

/-! ## Approximation in mean for merely integrable energy densities -/

variable {u w : X → Y}

omit [CompleteSpace Y]

theorem integrable_mix (hu : Integrable u μ) (n : ℕ) : Integrable (mix μ n u) μ :=
  ((smooth μ n).continuous.integrable_of_hasCompactSupport (compact μ n)).integrable_convolution
    (lsmul ℝ ℝ) hu

theorem norm_control (hu : Integrable u μ) (n : ℕ) :
    (∫ x, ‖mix μ n u x‖ ∂μ) ≤ ∫ x, ‖u x‖ ∂μ := by
  have h₁ := (smooth μ n).continuous.integrable_of_hasCompactSupport (μ:=μ) (compact μ n)
  have h₂ := integral_convolution (lsmul ℝ ℝ) h₁ hu.norm
  refine le_trans (b:=∫ x, mix μ n (fun y => ‖u y‖) x ∂μ) ?_ ?_
  · apply integral_mono (integrable_mix hu n).norm (integrable_mix hu.norm n)
    intro x
    simp only [formula]
    exact (norm_integral_le_integral_norm _).trans_eq (by
      simp only [norm_smul,Real.norm_of_nonneg (nonneg μ n _),smul_eq_mul])
  unfold mix
  rw [h₂,lsmul_apply,smul_eq_mul,mass_one,one_mul]

theorem difference (hu : Integrable u μ) (hw : Integrable w μ) (n : ℕ) :
    mix μ n (u-w) = mix μ n u - mix μ n w := by
  funext x
  rw [Pi.sub_apply,formula,formula,formula]
  simp only [Pi.sub_apply,smul_sub]
  exact integral_sub (mix_local_mem hu.locallyIntegrable n x) (mix_local_mem hw.locallyIntegrable n x)

theorem mean_estimate (hu : Integrable u μ) (hw : Integrable w μ) (n : ℕ) :
    (∫ x, ‖u x-mix μ n u x‖ ∂μ) ≤
      2*(∫ x, ‖u x-w x‖ ∂μ)+(∫ x, ‖w x-mix μ n w x‖ ∂μ) := by
  have ht := norm_control (hu.sub hw) n
  rw [difference hu hw] at ht
  have h₁ := (hu.sub hw).norm
  have h₂ := ((integrable_mix hu n).sub (integrable_mix hw n)).norm
  have h₃ := (hw.sub (integrable_mix hw n)).norm
  have hh := integral_mono (hu.sub (integrable_mix hu n)).norm ((h₁.add h₂).add h₃) (by
    intro x
    simp only [Pi.add_apply,Pi.sub_apply]
    have hz := norm_add_le ((u x-w x) - (mix μ n u x - mix μ n w x)) (w x-mix μ n w x)
    rw [show (u x-w x) - (mix μ n u x - mix μ n w x) + (w x-mix μ n w x) =
      u x-mix μ n u x by abel] at hz
    exact hz.trans (add_le_add (norm_sub_le _ _) le_rfl))
  rw [integral_add' (h₁.add h₂) h₃,integral_add' h₁ h₂] at hh
  simp only [Pi.sub_apply] at hh ht
  linarith

end Blur
end Paper
end
