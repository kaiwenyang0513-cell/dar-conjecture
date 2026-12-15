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

/-! ## From open time intervals to an almost everywhere bound -/

variable {J : Type*} [LinearOrder J] [Fintype J] {d : OrthonormalBasis J ℝ Y}
    {β : Y → Idx J p → ℝ} {l : ℕ}

theorem marginal_le (hb : Measurable β) (hu : OnTimes d K L T l r β)
    {A : Set ℝ} (ha : MeasurableSet A) :
    (∫⁻ s in A, R.timeMass K L T (expense d K L β) s ∂volume.restrict (Ioo 0 T)) ≤
      allowance l T r A := by
  obtain ⟨a,c,M,hc⟩ := h.bounds
  let : IsFiniteMeasure (allowance l T r) := allowance_finite l h.duration.2 r
  have hm := ha.preimage (clock_meas h.toTube hc.time_lip.continuousOn)
  rw [h.mass_on (expense_meas d K L hb) ha,A.measure_eq_iInf_isOpen]
  refine le_iInf fun O => le_iInf fun hi => le_iInf fun ho =>
    hu O ho _ (hm.inter h.toTube.opened.measurableSet) inter_subset_right ?_
  intro y hy
  rw [← clock_eq hy.2]
  exact hi hy.1

theorem marginal_ae (hb : Measurable β) (hu : OnTimes d K L T l r β) :
    ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      R.slicedMass K L (expense d K L β) s ≤ ENNReal.ofReal (((1-s)/(1-T))^l*r) := by
  have hh : R.timeMass K L T (expense d K L β) ≤ᵐ[volume.restrict (Ioo 0 T)]
      fun s => ENNReal.ofReal (Sweep.factor l T s) * ENNReal.ofReal r := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (h.mass_meas (expense_meas d K L hb))
    intro A ha _
    exact (h.marginal_le hb hu ha).trans_eq (withDensity_apply _ ha)
  filter_upwards [hh,ae_restrict_mem measurableSet_Ioo] with s hs hi
  rw [timeMass,indicator_of_mem hi] at hs
  exact hs.trans_eq (ENNReal.ofReal_mul (factor_nonneg l h.duration.2 hi)).symm

end Track

end NormalChart
end Paper
end
