module

public import Paper.PeriodAverage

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

open Compound DeRham Quadratic
variable {S W : Set X} {T : Current X p} {α β : Smooth X p} {M δ : ℝ}

open scoped MeasureTheory
variable [MeasurableSpace X] [BorelSpace X]

/-! ## The pairing is bounded by the mean square on a neighborhood of the carrier -/

theorem translated_integral {E : Type*} [NormedAddCommGroup E] {f : X → E}
    (ho : IsOpen W) (hf : IntegrableOn f W) (x : X)
    (hi : ∀ y ∈ closedBall (0:X) r, x+y ∈ W) :
    (∫ y in closedBall (0:X) r, ‖f (x+y)‖) ≤ ∫ y in W, ‖f y‖ := by
  have hm := ho.measurableSet
  rw [← integral_indicator measurableSet_closedBall,← integral_indicator hm,
    ← integral_add_left_eq_self (μ:=volume) (W.indicator (fun y => ‖f y‖)) x]
  have hh := ((integrable_indicator_iff hm).mpr hf.norm).comp_add_left x
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ =>
      indicator_nonneg (fun _ _ => norm_nonneg _) _) hh (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ closedBall (0:X) r
  · simp only [indicator_of_mem hy,indicator_of_mem (hi y hy),le_refl]
  rw [indicator_of_notMem hy]
  exact indicator_nonneg (fun _ _ => norm_nonneg _) _

omit [FiniteDimensional ℝ Y]

theorem average_norm [CompactSpace S] (ho : IsOpen W) (hs : IsCompact (closure W))
    (hi : ∀ x ∈ S, ∀ y ∈ closedBall (0:X) r, x+y ∈ W) (α : Smooth X p) :
    ‖⨍ y in closedBall (0:X) r, R.translates S α y‖ ≤
      (volume.real (closedBall (0:X) r))⁻¹ * ∫ x in W, ‖R.field α x‖ := by
  have ht := (R.translates S α).continuous.continuousOn.integrableOn_compact
    (isCompact_closedBall (0:X) r) (μ:=volume)
  have hf := ((R.field_continuous α).continuousOn.integrableOn_compact hs
    (μ:=volume)).mono_set subset_closure
  rw [setAverage_eq,norm_smul,Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [ContinuousMap.norm_le _ (integral_nonneg fun _ => norm_nonneg _)]
  intro x
  rw [ContinuousMap.integral_apply ht]
  exact (norm_integral_le_integral_norm _).trans (translated_integral ho hf x.val (hi _ x.property))

theorem mean_bound (ht : T.Cycle) (hb : T.BoundedOn S) (hs : IsCompact S)
    (ho : IsOpen W) (hw : IsCompact (closure W)) (hr : 0 < r)
    (hi : ∀ x ∈ S, ∀ y ∈ closedBall (0:X) r, x+y ∈ W) :
    ∃ C : ℝ, 0 < C ∧ ∀ α : Smooth X p, ClosedOn α W →
      |T α| ≤ C * Real.sqrt (size (volume.restrict W) (R.field α)) := by
  let := isCompact_iff_compactSpace.mp hs
  let : IsFiniteMeasure (volume.restrict W) :=
    isFiniteMeasure_restrict.mpr (lt_of_le_of_lt (measure_mono subset_closure)
      hw.measure_lt_top).ne
  obtain ⟨M,hM,h⟩ := R.restriction_bound hb
  let b := (volume.real (closedBall (0:X) r))⁻¹
  let z := Real.sqrt (size (volume.restrict W) (fun _ => (1:ℝ)))
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hb' : 0 ≤ b := by unfold b; positivity
  refine ⟨M*b*z+1,by positivity,fun α hα => ?_⟩
  have h₀ := R.periodLevel_lower h (R.average_level ht hb hα hr hi)
  apply h₀.trans
  apply (mul_le_mul_of_nonneg_left (R.average_norm ho hw hi α) hM).trans
  have hf : MemLp (R.field α) 2 (volume.restrict W) :=
    (memLp_two_iff_integrable_sq_norm (R.field_continuous α).aestronglyMeasurable).mpr
      ((((R.field_continuous α).norm.pow 2).continuousOn.integrableOn_compact hw).mono_set subset_closure)
  have h₁ : (∫ x in W, ‖R.field α x‖) ≤ z * Real.sqrt (size (volume.restrict W) (R.field α)) := by
    simpa only [norm_one,one_mul] using Quadratic.cauchy (memLp_const (1:ℝ)) hf
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ hb') hM).trans
  rw [add_mul,one_mul,mul_assoc,mul_assoc]
  exact le_add_of_nonneg_right (Real.sqrt_nonneg _)

end NormalChart
end Paper
end
