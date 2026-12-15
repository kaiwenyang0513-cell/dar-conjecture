module

public import Paper.NormalReference
public import Paper.RowFibers
public import Paper.RowsArea
public import Paper.ChartLaws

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

namespace Series
variable {B} (S : B.Series)
open Cells FaceGrowth

/-! ## Slicing the projected upper graph and discarding only null rims -/

theorem fiber_area (h : G.inside a b) (hv : MeasurableSet V) (hz : z ∈ T) :
    volume (Prod.mk z ⁻¹' B.rows a b V T) =
      ∫⁻ u in V, S.sheet a b u z ∂B.raw := by
  rw [S.sheet_integral h hv]
  rcases (B.valid (a,b,z)).eq_empty_or_nonempty with he|he
  · have hh : Prod.mk z ⁻¹' B.rows a b V T = ∅ := by
      ext y
      simp [B.row_iff,closedLabels,he]
    simp [hh,closedLabels,he]
  rw [B.row_fiber _ _ _ hz (B.regular he),B.chart.apply (B.regular he)
    ((B.decode_measurable hv).inter (show MeasurableSet (B.closedLabels (a,b,z)) from
      B.valid_labels _))]

theorem rows_integral (h : G.inside a b) (hv : MeasurableSet V) (ht : MeasurableSet T) :
    volume (B.rows a b V T) = ∫⁻ z in T, ∫⁻ u in V, S.sheet a b u z ∂B.raw := by
  rw [Measure.volume_eq_prod,Measure.prod_apply (B.rows_meas h hv ht),← lintegral_indicator ht]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ T
  · rw [indicator_of_mem hz,S.fiber_area h hv hz]
  have hh : Prod.mk z ⁻¹' B.rows a b V T = ∅ := by
    ext y
    simp [B.row_iff,hz]
  rw [indicator_of_notMem hz,hh,measure_empty]

omit [BorelSpace X] in
theorem sheet_face (h : G.inside a b) (hu : u ∈ B.M) (ht : MeasurableSet T) :
    (∫⁻ z in T, S.sheet a b u z) = chartLaw G B.split.project S.atNormal a b u T := by
  have hc : Convex ℝ (G.closedFace u B.split.project a b) :=
    (Face.convex (G.window h).convex _).linear_image B.split.project.toLinearMap
  have hf := measure_eq_zero_iff_ae_notMem.mp (hc.addHaar_frontier volume)
  rw [chartLaw,distribution,Patch.law,withDensity_apply _ ht,
    Measure.restrict_restrict ht,inter_comm,← Measure.restrict_restrict' ht,
    ← lintegral_indicator isOpen_interior.measurableSet]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hf] with z hz
  have he : u ∈ B.valid (a,b,z) ↔ z ∈ interior (G.closedFace u B.split.project a b) := by
    refine ⟨fun hv => ?_,fun hi => ⟨hu,h,interior_subset hi⟩⟩
    exact by_contradiction fun hn => hz ⟨subset_closure hv.2.2,hn⟩
  by_cases hm : u ∈ B.valid (a,b,z)
  · rw [sheet,indicator_of_mem hm,indicator_of_mem (he.mp hm)]
    rfl
  rw [sheet,indicator_of_notMem hm,indicator_of_notMem (mt he.mpr hm)]

end Series

end Band

end Coordinate

end Sections
end Paper
end
