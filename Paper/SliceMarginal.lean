module

public import Paper.SpatialRestriction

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
namespace NormalChart
variable {X Y I : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [LinearOrder I] [Fintype I]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] {K L D : Set Y} {i j : I} {x v : X}
    {s t r : ℝ} {z : ℝ × X} {u w : Y}
variable {N : NormalChart X Y I}

open WithLp
variable {R : NormalChart X Y I} {a b c : ℝ} {p : ℕ} {A U : Set X} {y : Y}

variable (R : NormalChart X Y I)

variable [Nontrivial Y]

open Equality Compound Sweep
variable {T M : ℝ}

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {f : Y → ℝ≥0∞}

/-! ## A measurable time marginal of the radial change of variables -/

def slicedMass (K L : Set Y) (f : Y → ℝ≥0∞) (s : ℝ) :=
  ∫⁻ x in R.contactDomain (blend K L s) L,
    ENNReal.ofReal (gap K L (R.normal (blend K L s) x) * R.area (blend K L s) x) *
      f (R.ray (blend K L s) x)

def timeMass (K L : Set Y) (T : ℝ) (f : Y → ℝ≥0∞) :=
  (Ioo (0:ℝ) T).indicator (R.slicedMass K L f)

namespace Track
variable {R} (h : R.Track K L T)
include h

theorem ray_meas : Measurable ((R.radialSlab K L T).indicator (R.path K L)) := by
  classical
  rw [← piecewise_eq_indicator]
  exact (show ContinuousOn (R.path K L) (R.radialSlab K L T) from
    fun _ hz => (h.path_deriv hz).continuousAt.continuousWithinAt).measurable_piecewise
      continuousOn_const h.opened.measurableSet

theorem mass_meas (hf : Measurable f) : Measurable (R.timeMass K L T f) := by
  let F : ℝ × X → ℝ≥0∞ := (R.radialSlab K L T).indicator fun z =>
    ENNReal.ofReal (R.jac (fderiv ℝ (R.path K L) z)) *
      f ((R.radialSlab K L T).indicator (R.path K L) z)
  have hm : Measurable F := (((R.jac_continuous.measurable.comp
    (measurable_fderiv ℝ (R.path K L))).ennreal_ofReal).mul
      (hf.comp h.ray_meas)).indicator h.opened.measurableSet
  have he : R.timeMass K L T f = fun s => ∫⁻ x, F (s,x) := by
    ext s
    by_cases hs : s ∈ Ioo (0:ℝ) T
    · have hd := h.toTube.window (h.toTube.in_bounds (Ioo_subset_Icc_self hs))
      rw [timeMass,indicator_of_mem hs,slicedMass,← lintegral_indicator
        (R.contact_open hd L).measurableSet]
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ R.contactDomain (blend K L s) L
      · have hz : (s,x) ∈ R.radialSlab K L T := ⟨hs,hx⟩
        unfold F
        rw [indicator_of_mem hx,indicator_of_mem hz,indicator_of_mem hz,h.flux hz]
        rfl
      unfold F
      rw [indicator_of_notMem hx,indicator_of_notMem
        (show (s,x) ∉ R.radialSlab K L T from fun hz => hx hz.2)]
    have hn (x : X) : (s,x) ∉ R.radialSlab K L T := fun hz => hs hz.1
    simp only [timeMass,indicator_of_notMem hs,F,indicator_of_notMem (hn _),lintegral_zero]
  rw [he]
  exact hm.lintegral_prod_right'

theorem mass_on (hf : Measurable f) {A : Set ℝ} (ha : MeasurableSet A) :
    (∫⁻ s in A, R.timeMass K L T f s ∂volume.restrict (Ioo 0 T)) =
    ∫⁻ y in (clock K L T ⁻¹' A) ∩ Sweep.region K L T, f y := by
  obtain ⟨a,c,M,hc⟩ := h.bounds
  have hm := ha.preimage (clock_meas h.toTube hc.time_lip.continuousOn)
  rw [← setLIntegral_indicator hm,h.integrate (hf.indicator hm),← lintegral_indicator ha]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro s hs
  have hd := h.toTube.window (h.toTube.in_bounds (Ioo_subset_Icc_self hs))
  by_cases he : s ∈ A
  · rw [indicator_of_mem he,timeMass,indicator_of_mem hs,slicedMass]
    apply setLIntegral_congr_fun (R.contact_open hd L).measurableSet
    intro x hx
    have hz : (s,x) ∈ R.radialSlab K L T := ⟨hs,hx⟩
    have hi : R.path K L (s,x) ∈ clock K L T ⁻¹' A := by
      rw [mem_preimage,clock_eq (h.into hz),h.time_path hz]
      exact he
    dsimp only
    rw [indicator_of_mem (show R.ray (blend K L s) x ∈ clock K L T ⁻¹' A from hi)]
  rw [indicator_of_notMem he]
  symm
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [ae_restrict_mem (R.contact_open hd L).measurableSet] with x hx
  have hz : (s,x) ∈ R.radialSlab K L T := ⟨hs,hx⟩
  have hi : R.path K L (s,x) ∉ clock K L T ⁻¹' A := by
    rw [mem_preimage,clock_eq (h.into hz),h.time_path hz]
    exact he
  rw [indicator_of_notMem (show R.ray (blend K L s) x ∉ clock K L T ⁻¹' A from hi),mul_zero]

end Track

end NormalChart
end Paper
end
