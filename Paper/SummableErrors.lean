module

public import Paper.FirstMean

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

/-! ## A single subsequence for the two smoothing scales -/

variable {u : X → Y} {φ : ℕ → ℕ}

def discrepancy (μ : Measure X) (u : X → Y) (n : ℕ) (x : X) :=
  ‖u x-mix μ n u x‖ + ‖u x-mix μ (fine n) u x‖

def series (μ : Measure X) (u : X → Y) (φ : ℕ → ℕ) (x : X) :=
  ∑' i, ENNReal.ofReal (discrepancy μ u (φ i) x)

omit [CompleteSpace Y] in
theorem discrepancy_mem (hu : Integrable u μ) (n : ℕ) : Integrable (discrepancy μ u n) μ :=
  (hu.sub (integrable_mix hu n)).norm.add (hu.sub (integrable_mix hu (fine n))).norm

theorem discrepancy_limit (hu : Integrable u μ) :
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (discrepancy μ u n x) ∂μ) atTop (𝓝 0) := by
  have hh := ENNReal.tendsto_ofReal ((mean_limit hu).add ((mean_limit hu).comp fine_grows))
  rw [add_zero,ENNReal.ofReal_zero] at hh
  apply hh.congr
  intro n
  rw [← ofReal_integral_eq_lintegral_ofReal (discrepancy_mem hu n)
    (Eventually.of_forall fun x => show 0 ≤ discrepancy μ u n x from
      add_nonneg (norm_nonneg _) (norm_nonneg _))]
  unfold discrepancy
  simp only [Function.comp_apply]
  rw [integral_add (show Integrable (fun x => ‖u x-mix μ n u x‖) μ from
    (hu.sub (integrable_mix hu n)).norm) (show Integrable (fun x => ‖u x-mix μ (fine n) u x‖) μ
      from (hu.sub (integrable_mix hu (fine n))).norm)]

omit [CompleteSpace Y] in
theorem series_meas (hu : Integrable u μ) (φ : ℕ → ℕ) :
    AEMeasurable (series μ u φ) μ :=
  AEMeasurable.tsum fun _ =>
    (discrepancy_mem hu _).aestronglyMeasurable.aemeasurable.ennreal_ofReal

theorem summable_choice (hu : Integrable u μ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∫⁻ x, series μ u φ x ∂μ) ≠ ⊤ := by
  have hh (i : ℕ) : ∀ᶠ n in atTop, (∫⁻ x, ENNReal.ofReal (discrepancy μ u n x) ∂μ) <
      (2⁻¹:ℝ≥0∞)^i :=
    (discrepancy_limit hu).eventually (gt_mem_nhds (bot_lt_iff_ne_bot.mpr (pow_ne_zero _ (by norm_num : (2⁻¹:ℝ≥0∞) ≠ 0))))
  obtain ⟨φ,hφ,hf⟩ := extraction_forall_of_eventually hh
  refine ⟨φ,hφ,?_⟩
  unfold series
  rw [lintegral_tsum (fun i =>
    (discrepancy_mem hu (φ i)).aestronglyMeasurable.aemeasurable.ennreal_ofReal)]
  exact ne_top_of_le_ne_top (by rw [ENNReal.tsum_geometric_two]; norm_num)
    (ENNReal.tsum_le_tsum (fun i => (hf i).le))

end Blur
end Paper
end
