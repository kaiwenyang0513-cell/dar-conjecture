module

public import Paper.BandCorrection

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

variable {X I : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [LinearOrder I] [Fintype I] [Nonempty I] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] [Nontrivial Y]
    {R : NormalChart X Y I} (h : R.Track (γ • K) L T) (hγ : 0 < γ)

variable {J : Type*} [LinearOrder J] [Fintype J] (e : OrthonormalBasis J ℝ Y)
    {p : ℕ} {β : Y → Idx J p → ℝ} {k : ℕ → ℕ} {W : Y → ℝ≥0∞}

/-! ## A measurable choice of coefficients on one piece of the normal space -/

def choice (γ T : ℝ) (β : Y → Idx J p → ℝ) (u : Y) :=
  Chords.mean volume (B.cellDomain γ T u) (Sweep.sharp e (γ • K) L β ∘ B.location γ u)

def normalChoice (γ T : ℝ) (β : Y → Idx J p → ℝ) (u : Y) :=
  pullVector e.toBasis e.toBasis (correction (γ • K) L u (B.velocity γ u))
    (B.choice e γ T β u)

variable {e} (H : Estimates e (γ • K) L T β k W)
include H

theorem choice_meas : Measurable (B.choice e γ T β) :=
  Chords.mean_meas (μ:=volume) (D:=B.cellDomain γ T)
    (b:=Sweep.sharp e (γ • K) L β ∘ Function.uncurry (B.location γ)) (B.domain_meas H.solution.tube.second.convex γ T)
    ((Sweep.sharp_meas e _ _ H.solution.meas).comp (B.location_meas γ))

theorem normalChoice_meas : Measurable (B.normalChoice e γ T β) :=
  measurable_pullVector e.toBasis e.toBasis (B.correction_meas H.solution.tube) (B.choice_meas H)

include h hγ

theorem chosen :
    ∀ᵐ y ∂volume.restrict (Sweep.region (γ • K) L T),
      bearing (γ • K) L T y ∈ B.M →
        DifferentiableAt ℝ (gradient (γ • K) L) y →
        pullVector e.toBasis e.toBasis (fderiv ℝ (Sweep.outward (γ • K) L) y)
          (B.normalChoice e γ T β (bearing (γ • K) L T y)) = β y := by
  rcases B.M.eq_empty_or_nonempty with he|he
  · simp [he]
  obtain ⟨S⟩ := B.series he
  have hm := (B.normalChoice_meas H).comp h.bearing_meas
  have ht := measurable_pullVector e.toBasis e.toBasis
    (measurable_fderiv ℝ (Sweep.outward (γ • K) L)) hm
  apply S.from_fibers h hγ ((measurableSet_of_differentiableAt ℝ _).imp
    (measurableSet_eq_fun ht H.solution.meas))
  filter_upwards [S.integrable_layers h hγ H.measurable H.finite,
    S.density_pos h.toTube hγ] with u hu hp
  have hc := B.fiber h.toTube hγ u
  let : (volume : Measure (ℝ × Rn B.k)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  filter_upwards [hc.select H (B.location_cont γ u).measurable
    (B.domain_finite h.second.compact _ _ _) (S.density_cont γ u).continuousOn hp hu,
    ae_restrict_mem hc.opened.measurableSet] with z he' hz
  rw [Function.comp_apply,bearing,indicator_of_mem (hc.inside hz),B.location_normal h.toTube hγ hz]
  intro hd
  obtain ⟨a,c,M,hc'⟩ := H.solution.controls
  exact (B.pull_correction e hc' hγ hz hd _).trans he'

end Sections.Coordinate.Band
end Paper
end
