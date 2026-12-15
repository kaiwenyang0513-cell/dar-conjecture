module

public import Paper.TimeArea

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

/-! ## Joint area density in the time and face parameters -/

def densityAt (γ : ℝ) (u : Y) (z : ℝ × Rn B.k) :=
  Paper.gap (γ • K) L u * (S.atNormal u).mass (timeline γ z)

def layer (γ T : ℝ) (f : Y → ℝ≥0∞) (u : Y) :=
  (B.cellDomain γ T u).indicator fun z =>
    ENNReal.ofReal (S.densityAt γ u z) * f (B.location γ u z)

omit [BorelSpace Y] in
theorem density_cont (γ : ℝ) (u : Y) : Continuous (S.densityAt γ u) :=
  continuous_const.mul (((S.atNormal u).mass_smooth (n:=1)).continuous.comp (timeline_cont _))

variable (h : Tube (γ • K) L T)
include h

theorem layer_meas (hf : Measurable f) : Measurable (Function.uncurry (S.layer γ T f)) := by
  have hm : Measurable (fun r : Y × (ℝ × Rn B.k) => S.densityAt γ r.1 r.2) :=
    ((area_speed_cont h.first h.second).measurable.comp measurable_fst).mul
      (S.mass_meas (B.split.measurable_slope.comp measurable_fst)
        ((timeline_cont _).measurable.comp measurable_snd))
  have he : Function.uncurry (S.layer γ T f) =
      {r : Y × (ℝ × Rn B.k) | r.2 ∈ B.cellDomain γ T r.1}.indicator
        (fun r => ENNReal.ofReal (S.densityAt γ r.1 r.2) * f (B.location γ r.1 r.2)) := by
    ext r
    by_cases hr : r.2 ∈ B.cellDomain γ T r.1 <;> simp [Function.uncurry,layer,hr]
  rw [he]
  exact (hm.ennreal_ofReal.mul (hf.comp (B.location_meas γ))).indicator
    (B.domain_meas h.second.convex γ T)

variable [Nontrivial Y]

theorem density_pos (hγ : 0 < γ) :
    ∀ᵐ u ∂B.normalMeasure, ∀ z ∈ B.cellDomain γ T u, 0 < S.densityAt γ u z := by
  filter_upwards [S.piece.good] with u hu
  intro z hz
  exact mul_pos (h.speed (B.location_hit h hγ hz) (B.unit hz.2.1.1)
    (B.location_face h hγ hz)) (hu.2.positive _ hz.2.1.2)

end Series

end Sections.Coordinate.Band
end Paper
end
