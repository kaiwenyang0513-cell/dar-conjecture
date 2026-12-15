module

public import Paper.AverageErrors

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

/-! ## Simultaneous domination of the smoothed values off a Borel null set -/

variable {u : X → Y}

theorem selected (hu : Integrable u μ) {P : X → Prop} (hP : ∀ᵐ y ∂μ, P y) :
    ∃ (φ : ℕ → ℕ) (W : X → ℝ≥0∞), StrictMono φ ∧ Measurable W ∧
      (∫⁻ y, W y ∂μ) ≠ ⊤ ∧ ∀ y, W y ≠ ⊤ → P y ∧ AtPoint μ u φ y (W y).toReal := by
  obtain ⟨φ,hφ,hf⟩ := summable_choice hu
  have hm := hu.norm.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hh : (∫⁻ y, ENNReal.ofReal ‖u y‖ + series μ u φ y ∂μ) ≠ ⊤ := by
    rw [lintegral_add_left' hm,← ofReal_integral_eq_lintegral_ofReal hu.norm
      (Eventually.of_forall fun _ => norm_nonneg _)]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,hf⟩
  obtain ⟨W,hW,h₁,h₂⟩ := cover_null (hm.add (series_meas hu φ)) hh hP
  refine ⟨φ,W,hφ,hW,h₁,fun y hy => ?_⟩
  obtain ⟨he,hp⟩ := h₂ y hy
  rw [he] at hy ⊢
  exact ⟨hp,controlled hy⟩

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] {p : X → Z}

theorem through_local (hu : Integrable u μ) (L : Y →L[ℝ] Z)
    (hh : ∀ᵐ y ∂μ, y ∈ U → L (u y) = p y) (hi : closedBall x (radius n) ⊆ U) :
    L (mix μ n u x) = mix μ n p x := by
  rw [formula,← L.integral_comp_comm (mix_local_mem hu.locallyIntegrable n x),formula]
  apply integral_congr_ae
  filter_upwards [shift_ae hh x] with z hz
  rw [map_smul]
  by_cases hm : mollifier μ n z = 0
  · rw [hm,zero_smul,zero_smul]
  rw [hz (hi (kernel_support x n hm))]

end Blur
end Paper
end
