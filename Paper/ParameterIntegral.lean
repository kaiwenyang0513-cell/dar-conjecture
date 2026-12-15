module

public import Paper.Hessian

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace DeRham
open ContinuousAlternatingMap
open scoped ContDiff
universe u
open Metric
variable {E F : Type u} {Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {S : Set Y} {μ : Measure Y} [IsLocallyFiniteMeasure μ] {f : E × Y → F}

/-! ## Smooth integration over a fixed compact parameter set -/

def firstD (f : E × Y → F) (p : E × Y) :=
  (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ E Y)

omit [CompleteSpace F] [FiniteDimensional ℝ E] [MeasurableSpace Y] [BorelSpace Y] in
theorem firstD_smooth (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (firstD f) :=
  (h.fderiv_right (m:=∞) (by simp)).clm_comp contDiff_const

omit [CompleteSpace F] [FiniteDimensional ℝ E] [MeasurableSpace Y] [BorelSpace Y] in
theorem firstD_has (h : ContDiff ℝ ∞ f) (x : E) (y : Y) :
    HasFDerivAt (fun t => f (t,y)) (firstD f (x,y)) x := by
  have hh : HasFDerivAt (fun t : E => (t,y)) (ContinuousLinearMap.inl ℝ E Y) x :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  exact ((h.differentiable (by simp)) _).hasFDerivAt.comp x hh

variable [SecondCountableTopology Y]

omit [CompleteSpace F] in
theorem integral_has (h : ContDiff ℝ ∞ f) (hs : IsCompact S) (μ : Measure Y)
    [IsLocallyFiniteMeasure μ] (x : E) :
    HasFDerivAt (fun z => ∫ y in S, f (z,y) ∂μ) (∫ y in S, firstD f (x,y) ∂μ) x := by
  obtain ⟨M,hM⟩ := ((isCompact_closedBall x 1).prod hs).exists_bound_of_continuousOn
    (firstD_smooth h).continuous.continuousOn
  have hc (z : E) : Continuous (fun y => f (z,y)) := h.continuous.comp
    (continuous_const.prodMk continuous_id)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F':=fun z y => firstD f (z,y)) (F:=fun z y => f (z,y)) (bound:=fun _ => M)
    (closedBall_mem_nhds _ zero_lt_one) (Eventually.of_forall fun z => (hc z).aestronglyMeasurable)
    ((hc _).continuousOn.integrableOn_compact hs)
    ((firstD_smooth h).continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    ?_ (continuous_const.continuousOn.integrableOn_compact hs)
    (Eventually.of_forall (fun y z _ => firstD_has h z y))
  filter_upwards [ae_restrict_mem hs.measurableSet] with y hy
  exact fun z hz => hM (z,y) ⟨hz,hy⟩

theorem integral_smooth (h : ContDiff ℝ ∞ f) (hs : IsCompact S) (μ : Measure Y)
    [IsLocallyFiniteMeasure μ] : ContDiff ℝ ∞ (fun z => ∫ y in S, f (z,y) ∂μ) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing F with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun z =>
      (integral_has h hs μ z).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun z => (integral_has h hs μ z).differentiableAt,by simp,?_⟩
    rw [show fderiv ℝ (fun z => ∫ y in S, f (z,y) ∂μ) =
      fun z => ∫ y in S, firstD f (z,y) ∂μ from funext fun z => (integral_has h hs μ z).fderiv]
    exact ih (firstD_smooth h)

end DeRham
end Paper
end
