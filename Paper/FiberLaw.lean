module

public import Paper.FiberDensity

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

/-! ## Restriction of the area law to the open face at each time -/

variable (h : Tube (γ • K) L T) (hγ : 0 < γ)
include h hγ

omit [BorelSpace Y] in
theorem sliced (hs : s ∈ Ioo (0:ℝ) T) (hu : u ∈ B.M) (f : Y → ℝ≥0∞) :
    (∫⁻ w, S.sheet (γ*(1-s)) s u w *
      sliceTest (γ • K) L f (u,B.record u (γ*(1-s),s,w))) =
    ∫⁻ w, S.layer γ T f u (s,w) := by
  let a := γ*(1-s)
  have ha : 0 < a := mul_pos hγ (sub_pos.mpr (hs.2.trans h.duration.2))
  have hi := G.positive ha.le hs.1.le (add_pos ha hs.1)
  have hc : Convex ℝ (G.closedFace u B.split.project a s) :=
    (Face.convex (G.window hi).convex _).linear_image B.split.project.toLinearMap
  apply lintegral_congr_ae
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hc.addHaar_frontier volume)] with w hw
  have he : u ∈ B.valid (a,s,w) ↔ u ∈ B.active (a,s,w) := by
    refine ⟨fun hv => ⟨hu,hi,?_⟩,fun hv => B.active_valid _ hv⟩
    exact by_contradiction fun hn => hw ⟨subset_closure hv.2.2,hn⟩
  have hd : (s,w) ∈ B.cellDomain γ T u ↔
      u ∈ B.valid (a,s,w) ∧ B.record u (a,s,w) ∈ interior L := by
    rw [he]
    exact and_iff_right hs
  rw [sheet,layer,sliceTest]
  by_cases hv : u ∈ B.valid (a,s,w)
  · rw [indicator_of_mem hv]
    by_cases hl : B.record u (a,s,w) ∈ interior L
    · have hm := hd.mpr ⟨hv,hl⟩
      have hg := h.speed (B.location_hit h hγ hm) (B.unit hu) (B.location_face h hγ hm)
      rw [indicator_of_mem hl,indicator_of_mem hm,densityAt,ENNReal.ofReal_mul hg.le,
        mul_left_comm,← mul_assoc]
      rfl
    rw [indicator_of_notMem hl,indicator_of_notMem (mt hd.mp (fun hh => hl hh.2)),
      mul_zero,mul_zero]
  rw [indicator_of_notMem hv,indicator_of_notMem (mt hd.mp (fun hh => hv hh.1)),zero_mul]

variable [Nontrivial Y]

theorem law_at (hs : s ∈ Ioo (0:ℝ) T) (hf : Measurable f) :
    (∫⁻ v in B.M ×ˢ univ, sliceTest (γ • K) L f v ∂Area.law (blend (γ • K) L s)) =
    ∫⁻ u, ∫⁻ w, S.layer γ T f u (s,w) ∂volume ∂B.normalMeasure := by
  have ha := mul_pos hγ (sub_pos.mpr (hs.2.trans h.duration.2))
  have hi := G.positive ha.le hs.1.le (add_pos ha hs.1)
  rw [← body_time G hγ (h.in_bounds (Ioo_subset_Icc_self hs)),
    S.integrate hi (sliceTest_meas h.first h.second hf)]
  apply lintegral_congr_ae
  filter_upwards [B.from_raw.ae_le B.in_piece] with u hu
  exact S.sliced h hγ hs hu f

end Series

end Sections.Coordinate.Band
end Paper
end
