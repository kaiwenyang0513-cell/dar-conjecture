module

public import Paper.HorizontalRows

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {K L D : Set X} {μ : Measure X} [μ.IsAddHaarMeasure]

local notation "d" => Module.finrank ℝ X

namespace Sections
open ConvexVol.Radial Metric SupportSets CutFamily
variable {P Q R : Set X} {s γ ε η a b α β r : ℝ} {N : ℕ} [NeZero N] {U : Rotation X N}
    {u x y z : X}

namespace Coordinate
open WithLp Compound DirectionsLemma
variable {k m n : ℕ} {v : Fin k → X} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y]

open Module
variable {G : Generators K L} {C : Split X k m}

namespace Band
variable (B : Band G)

open Homogeneous
open scoped MatrixOrder
variable {p q : Param B.k} {j : ℕ} {w : Rn B.m}

variable {V : Set X} {T : Set (Rn B.k)} {z : Rn B.k} {y : Rn B.m}

/-! ## Returning from slopes to normals on the common measurable piece -/

def raw : Measure X := B.ref.map B.decode

theorem in_labels : ∀ᵐ w ∂B.ref, w ∈ B.labels := ae_restrict_mem B.label_set

theorem in_piece : ∀ᵐ u ∂B.raw, u ∈ B.M := by
  rw [raw,ae_map_iff (p:=fun u => u ∈ B.M) B.decode_measurable.aemeasurable B.measurable]
  exact B.in_labels.mono fun _ hw => (B.slope_decode hw).1

theorem map_raw : B.raw.map B.split.slope = B.ref := by
  rw [raw,Measure.map_map B.split.measurable_slope B.decode_measurable]
  refine (Measure.map_congr (g:=id) ?_).trans Measure.map_id
  exact B.in_labels.mono fun _ hw => (B.slope_decode hw).2

omit [BorelSpace X] in
theorem decode_valid (hw : w ∈ B.labels) :
    B.decode w ∈ B.valid p ↔ w ∈ B.closedLabels p := by
  refine ⟨fun hv => ⟨_,hv,(B.slope_decode hw).2⟩,?_⟩
  rintro ⟨u,hu,rfl⟩
  rw [B.decode_slope hu.1]
  exact hu

namespace Series
variable {B} (S : B.Series)

def atNormal (u : X) := S.family (B.split.slope u)

def sheet (a b : ℝ) (u : X) (z : Rn B.k) :=
  (B.valid (a,b,z)).indicator (fun v => ENNReal.ofReal ((S.atNormal v).mass (a,b,z))) u

theorem sheet_meas (h : G.inside a b) : Measurable (Function.uncurry (S.sheet a b)) := by
  have he : Function.uncurry (S.sheet a b) = (B.source a b).indicator (fun t =>
      ENNReal.ofReal ((S.atNormal t.1).mass (a,b,t.2))) := by
    ext t
    by_cases ht : t.1 ∈ B.valid (a,b,t.2) <;> simp [Function.uncurry,sheet,source,ht]
  rw [he]
  exact (S.mass_meas (B.split.measurable_slope.comp measurable_fst)
    (measurable_const.prodMk (measurable_const.prodMk measurable_snd))).ennreal_ofReal.indicator
      (B.source_meas h)

theorem sheet_integral (h : G.inside a b) (hv : MeasurableSet V) (z : Rn B.k) :
    (∫⁻ u in V, S.sheet a b u z ∂B.raw) =
      (B.chart.measure (B.sliceAt (a,b,z))) (B.decode ⁻¹' V ∩ B.closedLabels (a,b,z)) := by
  have hm : Measurable (fun u => S.sheet a b u z) :=
    (S.sheet_meas h).comp (measurable_id.prodMk measurable_const)
  have ht := B.decode_measurable hv
  rw [raw,setLIntegral_map hv hm B.decode_measurable,
    ← Measure.restrict_apply ht,S.closed_weight,withDensity_apply _ ht,
    Measure.restrict_restrict ht,inter_comm,← Measure.restrict_restrict' ht]
  rw [← lintegral_indicator (show MeasurableSet (B.closedLabels (a,b,z)) from B.valid_labels _)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae B.in_labels] with w hw
  by_cases hc : w ∈ B.closedLabels (a,b,z)
  · rw [sheet,indicator_of_mem ((B.decode_valid hw).mpr hc),indicator_of_mem hc,atNormal,
      (B.slope_decode hw).2,weight]
  rw [sheet,indicator_of_notMem (mt (B.decode_valid hw).mp hc),indicator_of_notMem hc]

end Series

end Band

end Coordinate

end Sections
end Paper
end
