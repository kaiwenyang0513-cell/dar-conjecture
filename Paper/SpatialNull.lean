module

public import Paper.SliceMarginal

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

namespace Track
variable {R} (h : R.Track K L T)
include h

/-! ## Null sets for the volume sweep are negligible on almost all spatial slices -/

theorem null_slices {P : Y → Prop}
    (hh : ∀ᵐ y ∂volume.restrict (Sweep.region K L T), P y) :
    ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      ∀ᵐ x ∂volume.restrict (R.contactDomain (blend K L s) L), P (R.ray (blend K L s) x) := by
  obtain ⟨V,hv,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hh)
  let φ : Y → ℝ≥0∞ := V.indicator 1
  have hf : Measurable φ := measurable_const.indicator hm
  have hu : (∫⁻ s in Ioo 0 T, R.timeMass K L T φ s) = 0 := by
    have he := h.mass_on hf MeasurableSet.univ
    rw [Measure.restrict_univ,preimage_univ,univ_inter] at he
    rw [he]
    exact (lintegral_indicator_one hm).trans hz
  filter_upwards [(lintegral_eq_zero_iff (h.mass_meas hf)).mp hu,
    ae_restrict_mem measurableSet_Ioo] with s hs hi
  rw [timeMass,indicator_of_mem hi,slicedMass,Pi.zero_apply] at hs
  let D := blend K L s
  have ht := h.toTube.in_bounds (Ioo_subset_Icc_self hi)
  have hd := h.toTube.window ht
  obtain ⟨a,ha⟩ := h.toTube.ball ht
  have hc := (area_speed_cont h.first h.second).comp (R.normal_continuous hd ha)
  have he := (hc.mul (R.area_continuous hd ha)).measurable.ennreal_ofReal.mul
    (hf.comp (R.ray_continuous hd).measurable)
  filter_upwards [(lintegral_eq_zero_iff he).mp hs,
    ae_restrict_mem (R.contact_open hd L).measurableSet] with x hx hx'
  have hw : (s,x) ∈ R.radialSlab K L T := ⟨hi,hx'⟩
  have hg := h.toTube.gap_pos (h.into hw)
  rw [h.normal_path hw] at hg
  by_contra hn
  have hp := (ENNReal.ofReal_pos.mpr (mul_pos hg (R.area_pos hd x))).ne'
  have h₁ : φ (R.ray D x) = 1 := indicator_of_mem (hv hn) _
  exact hp ((mul_eq_zero.mp hx).resolve_right (h₁.trans_ne one_ne_zero))

end Track

end NormalChart
end Paper
end
