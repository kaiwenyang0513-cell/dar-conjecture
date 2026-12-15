module

public import Paper.PeriodRestriction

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

/-! ## Averaging translates preserves the period -/

open scoped MeasureTheory
omit [FiniteDimensional ℝ Y]
variable [MeasurableSpace X] [BorelSpace X]

def translates (S : Set X) (α : Smooth X p) : C(X,C(S,Idx I p → ℝ)) :=
  ContinuousMap.curry ⟨fun z : X × S => R.field α (z.2.val + z.1),
    (R.field_continuous α).comp ((continuous_subtype_val.comp continuous_snd).add continuous_fst)⟩

omit [MeasurableSpace X] [BorelSpace X] in
theorem translate_level {y : X} (ht : T.Cycle) (hb : T.BoundedOn S) (hα : ClosedOn α W)
    (hi : ∀ x ∈ S, ∀ y ∈ closedBall (0:X) r, x+y ∈ W)
    (hy : y ∈ closedBall (0:X) r) : R.translates S α y ∈ R.periodLevel S T (T α) := by
  have hf : ContDiff ℝ ∞ (fun z : X => z+y) := contDiff_id.add contDiff_const
  refine subset_closure ⟨pull _ hf α,ht.straight hb hα hf ?_,?_⟩
  · intro x hx t ht'
    rw [add_sub_cancel_left]
    refine hi _ hx _ (mem_closedBall_zero_iff.mpr ?_)
    rw [norm_smul,Real.norm_of_nonneg ht'.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht'.2).trans (mem_closedBall_zero_iff.mp hy)
  apply ContinuousMap.ext
  intro x
  change Bochner.coefficients _ _ ((pull _ hf α).val _) = R.field α (x.val+y)
  have hD : HasFDerivAt (fun z : X => z+y) (ContinuousLinearMap.id ℝ X) x.val :=
    (hasFDerivAt_id _).add_const _
  rw [pull_apply,hD.fderiv]
  rfl

theorem average_level [CompactSpace S] (ht : T.Cycle) (hb : T.BoundedOn S)
    (hα : ClosedOn α W) (hr : 0 < r)
    (hi : ∀ x ∈ S, ∀ y ∈ closedBall (0:X) r, x+y ∈ W) :
    (⨍ y in closedBall (0:X) r, R.translates S α y) ∈ R.periodLevel S T (T α) := by
  let D := closedBall (0:X) r
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  let : NeZero (volume.restrict D) :=
    ⟨by
      intro he
      have h := congrArg (fun m : Measure X => m univ) he
      simp only [Measure.restrict_apply_univ,Measure.coe_zero,Pi.zero_apply] at h
      exact (measure_closedBall_pos volume (0:X) hr).ne' h⟩
  apply (R.periodLevel_convex S T (T α)).average_mem isClosed_closure
  · filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
    exact R.translate_level ht hb hα hi hy
  exact (R.translates S α).continuous.continuousOn.integrableOn_compact (isCompact_closedBall _ _)

end NormalChart
end Paper
end
