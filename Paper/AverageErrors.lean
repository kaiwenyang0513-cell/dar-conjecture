module

public import Paper.SummableErrors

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

/-! ## A common majorant, including exceptional points -/

variable {u : X → Y} {φ : ℕ → ℕ}

structure AtPoint (μ : Measure X) (u : X → Y) (φ : ℕ → ℕ) (x : X) (B : ℝ) : Prop where
  coarse : Tendsto (fun i => mix μ (φ i) u x) atTop (𝓝 (u x))
  inner : Tendsto (fun i => mix μ (fine (φ i)) u x) atTop (𝓝 (u x))
  bound : ∀ i, ‖mix μ (φ i) u x‖ ≤ B

omit [CompleteSpace Y] [FiniteDimensional ℝ X] [BorelSpace X] [μ.IsAddHaarMeasure] in
theorem controlled (hx : ENNReal.ofReal ‖u x‖ + series μ u φ x ≠ ⊤) :
    AtPoint μ u φ x (ENNReal.ofReal ‖u x‖ + series μ u φ x).toReal := by
  have hh : series μ u φ x ≠ ⊤ := (ENNReal.add_ne_top.mp hx).2
  have hp (n) : 0 ≤ discrepancy μ u n x := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have ht : Tendsto (fun i => discrepancy μ u (φ i) x) atTop (𝓝 0) := by
    unfold series at hh
    simpa only [ENNReal.toReal_ofReal (hp _)] using (ENNReal.summable_toReal hh).tendsto_atTop_zero
  constructor
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => norm_nonneg _)
    intro i
    dsimp only
    rw [norm_sub_rev]
    exact le_add_of_nonneg_right (norm_nonneg _)
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => norm_nonneg _)
    intro i
    dsimp only
    rw [norm_sub_rev]
    exact le_add_of_nonneg_left (norm_nonneg _)
  intro i
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hh,ENNReal.toReal_ofReal (norm_nonneg _)]
  have he : ENNReal.ofReal (discrepancy μ u (φ i) x) ≤ series μ u φ x :=
    ENNReal.le_tsum (f:=fun j => ENNReal.ofReal (discrepancy μ u (φ j) x)) i
  have hb := (ENNReal.ofReal_le_iff_le_toReal hh).mp he
  refine (norm_le_norm_add_norm_sub' _ _).trans (add_le_add le_rfl ?_)
  rw [norm_sub_rev]
  unfold discrepancy at hb
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans hb

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [BorelSpace X]
    [HasContDiffBump X] [μ.IsAddHaarMeasure] in
theorem cover_null {w : X → ℝ≥0∞} (hw : AEMeasurable w μ)
    (hi : (∫⁻ x, w x ∂μ) ≠ ⊤) {P : X → Prop} (hP : ∀ᵐ x ∂μ, P x) :
    ∃ W : X → ℝ≥0∞, Measurable W ∧ (∫⁻ x, W x ∂μ) ≠ ⊤ ∧
      ∀ x, W x ≠ ⊤ → W x = w x ∧ P x := by
  classical
  obtain ⟨S,hs,hm,h₀⟩ := exists_measurable_superset_of_null
    (ae_iff.mp ((hw.ae_eq_mk.symm).and hP))
  let W := S.piecewise (fun _ => (⊤:ℝ≥0∞)) (hw.mk w)
  have he (x) (hx : x ∉ S) : W x = w x ∧ P x := by
    rw [show W x = hw.mk w x from piecewise_eq_of_notMem _ _ _ hx]
    exact of_not_not (fun hn => hx (hs hn))
  refine ⟨W,measurable_const.piecewise hm hw.measurable_mk,?_,fun x hx => he x ?_⟩
  · have hh : W =ᵐ[μ] w := (measure_eq_zero_iff_ae_notMem.mp h₀).mono fun x hx => (he x hx).1
    rwa [lintegral_congr_ae hh]
  intro hh
  exact hx (piecewise_eq_of_mem _ _ _ hh)

end Blur
end Paper
end
