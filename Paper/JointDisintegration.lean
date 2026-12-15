module

public import Paper.FiberLaw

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
variable {B} (S : B.Series) {f : Y → ℝ≥0∞}

variable {X I : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [LinearOrder I] [Fintype I] [Nonempty I] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] [Nontrivial Y]
    {R : NormalChart X Y I} (h : R.Track (γ • K) L T) (hγ : 0 < γ)

/-! ## Fubini and the joint disintegration by normal and open fiber -/

include h hγ

theorem disintegrate (hf : Measurable f) :
    (∫⁻ y in Sweep.region (γ • K) L T, (bearing (γ • K) L T ⁻¹' B.M).indicator f y) =
    ∫⁻ u, ∫⁻ z, S.layer γ T f u z ∂volume ∂B.normalMeasure := by
  let : IsFiniteMeasure B.normalMeasure := B.finite_normal S.nonempty
  have hm := S.layer_meas h.toTube hf
  have ht : Measurable (Function.uncurry (fun s : ℝ => fun u : Y =>
      ∫⁻ w, S.layer γ T f u (s,w))) := by
    have hv : Measurable (Function.uncurry (fun q : ℝ × Y => fun w : Rn B.k =>
        S.layer γ T f q.2 (q.1,w))) :=
      hm.comp (measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd))
    exact hv.lintegral_prod_right
  rw [h.on_normals B.measurable hf,← lintegral_indicator measurableSet_Ioo]
  trans ∫⁻ s, ∫⁻ u, ∫⁻ w, S.layer γ T f u (s,w) ∂volume ∂B.normalMeasure ∂volume
  · apply lintegral_congr
    intro s
    by_cases hs : s ∈ Ioo (0:ℝ) T
    · rw [indicator_of_mem hs,S.law_at h.toTube hγ hs hf]
    have hi (u : Y) (w : Rn B.k) : (s,w) ∉ B.cellDomain γ T u := fun he => hs he.1
    simp only [indicator_of_notMem hs,layer,indicator_of_notMem (hi _ _),lintegral_zero]
  rw [lintegral_lintegral_swap ht.aemeasurable]
  refine lintegral_congr fun u => ?_
  have hn : Measurable (S.layer γ T f u) := hm.comp (measurable_const.prodMk measurable_id)
  rw [Measure.volume_eq_prod,lintegral_prod _ hn.aemeasurable]

theorem integrable_layers (hf : Measurable f) (hi : (∫⁻ x, f x) ≠ ⊤) :
    ∀ᵐ u ∂B.normalMeasure,
      (∫⁻ z in B.cellDomain γ T u, ENNReal.ofReal (S.densityAt γ u z) *
        f (B.location γ u z)) ≠ ⊤ := by
  have hu : (∫⁻ u, ∫⁻ z, S.layer γ T f u z ∂volume ∂B.normalMeasure) ≠ ⊤ := by
    rw [← S.disintegrate h hγ hf,setLIntegral_indicator
      (B.measurable.preimage h.bearing_meas)]
    exact ne_of_lt ((setLIntegral_le_lintegral _ _).trans_lt (lt_top_iff_ne_top.mpr hi))
  filter_upwards [ae_lt_top (S.layer_meas h.toTube hf).lintegral_prod_right hu] with u he
  rw [← lintegral_indicator (B.domain_open _ _ _).measurableSet]
  exact he.ne

end Series

end Sections.Coordinate.Band
end Paper
end
