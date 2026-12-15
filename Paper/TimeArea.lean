module

public import Paper.SweepIntegration
public import Paper.BandFiber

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

/-! ## The spatial area law at a fixed time in the sweep -/

def bearing (K L : Set Y) (T : ℝ) := (Sweep.region K L T).indicator (Sweep.outward K L)

omit [Nontrivial Y] [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y] in
theorem area_speed_cont (hk : Window K) (hl : Window L) : Continuous (gap K L) :=
  hl.continuous.sub hk.continuous

def sliceTest (K L : Set Y) (f : Y → ℝ≥0∞) (v : Y × Y) :=
  ENNReal.ofReal (gap K L v.1) * (interior L).indicator f v.2

omit [Nontrivial Y] [FiniteDimensional ℝ Y] in
theorem sliceTest_meas (hk : Window K) (hl : Window L) (hf : Measurable f) :
    Measurable (sliceTest K L f) :=
  ((area_speed_cont hk hl).measurable.comp measurable_fst).ennreal_ofReal.mul
    ((hf.indicator isOpen_interior.measurableSet).comp measurable_snd)

namespace Track
variable {R} (h : R.Track K L T)
include h

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem bearing_meas : Measurable (bearing K L T) := by
  classical
  obtain ⟨a,c,M,hc⟩ := h.bounds
  let C := (1+c⁻¹*(M+M))/((1-T)*a)
  have hh : LipschitzOnWith (Real.toNNReal C) (Sweep.outward K L) (Sweep.region K L T) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_eq_norm,dist_eq_norm]
    exact (hc.normal_bound hx hy).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _))
  rw [bearing,← piecewise_eq_indicator]
  exact hh.continuousOn.measurable_piecewise continuousOn_const h.toTube.opened.measurableSet

variable [Nonempty I] {V : Set Y}

theorem slice_law (hs : s ∈ Ioo (0:ℝ) T) (hv : MeasurableSet V) (hf : Measurable f) :
    (∫⁻ x in R.contactDomain (blend K L s) L,
      ENNReal.ofReal (gap K L (R.normal (blend K L s) x) * R.area (blend K L s) x) *
      (bearing K L T ⁻¹' V).indicator f (R.ray (blend K L s) x)) =
    ∫⁻ v in V ×ˢ univ, sliceTest K L f v ∂Area.law (blend K L s) := by
  have hi := h.toTube.in_bounds (Ioo_subset_Icc_self hs)
  obtain ⟨a,ha⟩ := h.toTube.ball hi
  have hd := h.toTube.window hi
  rw [← lintegral_indicator (hv.prod MeasurableSet.univ),R.law_chart hd ha
    ((sliceTest_meas h.first h.second hf).indicator (hv.prod MeasurableSet.univ)),
    ← lintegral_indicator (R.contact_open hd L).measurableSet]
  apply lintegral_congr
  intro x
  let D := blend K L s
  have he : (R.normal D x,R.ray D x) ∈ V ×ˢ (univ : Set Y) ↔ R.normal D x ∈ V :=
    and_iff_left (mem_univ _)
  by_cases hx : x ∈ R.contactDomain D L
  · have hz : (s,x) ∈ R.radialSlab K L T := ⟨hs,hx⟩
    have ht : R.ray D x ∈ bearing K L T ⁻¹' V ↔ R.normal D x ∈ V := by
      change bearing K L T (R.path K L (s,x)) ∈ V ↔ _
      rw [bearing,indicator_of_mem (h.into hz),h.normal_path hz]
    rw [indicator_of_mem hx]
    by_cases hm : R.normal D x ∈ V
    · rw [indicator_of_mem (ht.mpr hm),indicator_of_mem (he.mpr hm),sliceTest,
        indicator_of_mem (show R.ray D x ∈ interior L from hx),mul_comm _ (R.area D x),
        ENNReal.ofReal_mul (R.area_pos hd x).le,mul_assoc]
    rw [indicator_of_notMem (mt ht.mp hm),indicator_of_notMem (mt he.mp hm),mul_zero,mul_zero]
  rw [indicator_of_notMem hx]
  by_cases hm : R.normal D x ∈ V
  · rw [indicator_of_mem (he.mpr hm),sliceTest,
      indicator_of_notMem (show R.ray D x ∉ interior L from hx),mul_zero,mul_zero]
  rw [indicator_of_notMem (mt he.mp hm),mul_zero]

theorem on_normals (hv : MeasurableSet V) (hf : Measurable f) :
    (∫⁻ y in Sweep.region K L T, (bearing K L T ⁻¹' V).indicator f y) =
    ∫⁻ s in Ioo (0:ℝ) T, ∫⁻ v in V ×ˢ univ,
      sliceTest K L f v ∂Area.law (blend K L s) := by
  rw [h.integrate (hf.indicator (hv.preimage h.bearing_meas))]
  exact setLIntegral_congr_fun measurableSet_Ioo fun _ hs => h.slice_law hs hv hf

end Track

end NormalChart
end Paper
end
