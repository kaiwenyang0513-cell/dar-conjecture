module

public import Paper.JointDisintegration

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
open Coordinate Compound Sweep
namespace Sections.Coordinate.Band

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] {K L : Set Y} {G : Generators K L}
    (B : Band G) {u : Y} {γ T s t : ℝ} {z z' : ℝ × Rn B.k}

open NormalChart
namespace Series
variable {B} (S : B.Series) {φ : Y → ℝ≥0∞}

variable {X I : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [LinearOrder I] [Fintype I] [Nonempty I] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] [Nontrivial Y]
    {R : NormalChart X Y I} (h : R.Track (γ • K) L T) (hγ : 0 < γ)

/-! ## Transferring an almost everywhere statement from the fibers -/

include S h hγ

theorem from_fibers {P : Y → Prop} (hm : MeasurableSet {y | P y})
    (hp : ∀ᵐ u ∂B.normalMeasure, ∀ᵐ z ∂volume.restrict (B.cellDomain γ T u),
      P (B.location γ u z)) :
    ∀ᵐ y ∂volume.restrict (Sweep.region (γ • K) L T),
      bearing (γ • K) L T y ∈ B.M → P y := by
  let φ : Y → ℝ≥0∞ := {y | P y}ᶜ.indicator 1
  have hf : Measurable φ := measurable_const.indicator hm.compl
  have hz : (∫⁻ y in Sweep.region (γ • K) L T, (bearing (γ • K) L T ⁻¹' B.M).indicator φ y)
      = 0 := by
    rw [S.disintegrate h hγ hf]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hp] with u hu
    rw [layer,lintegral_indicator (B.domain_open _ _ _).measurableSet]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hu] with z hz
    have he : B.location γ u z ∉ {y | P y}ᶜ := notMem_compl_iff.mpr hz
    unfold φ
    rw [indicator_of_notMem he,mul_zero]
  filter_upwards [(lintegral_eq_zero_iff (hf.indicator
    (B.measurable.preimage h.bearing_meas))).mp hz] with y hy hu
  by_contra hn
  have he : y ∈ {y | P y}ᶜ := hn
  unfold φ at hy
  rw [indicator_of_mem (show y ∈ bearing (γ • K) L T ⁻¹' B.M from hu),
    indicator_of_mem he,Pi.one_apply,Pi.zero_apply] at hy
  exact one_ne_zero hy

end Series

end Sections.Coordinate.Band
end Paper
end
