module

public import Paper.OuterWeight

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

open ConvexVol.Radial Metric SupportSets CutFamily

namespace Exterior
variable {x y u v : X} {t T : ℝ}

/-! ## One-dimensional integration when a segment is added to a fiber -/

structure BoundedTest {Y : Type*} [MeasurableSpace Y] (f : Y → ℝ) : Prop where
  meas : Measurable f
  bound : ∃ B, ∀ y, ‖f y‖ ≤ B

theorem Weight.bounded {f : X → X → ℝ} (h : Weight D f) (hd : Solid D) :
    BoundedTest (extension hd f) := by
  obtain ⟨M,_,hm⟩ := test_bound hd h.cont
  exact ⟨h.measurable hd,M,hm⟩

namespace BoundedTest

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

theorem comp {f : B → ℝ} (h : BoundedTest f) {g : A → B} (hg : Measurable g) :
    BoundedTest (fun x => f (g x)) :=
  ⟨h.meas.comp hg,by obtain ⟨M,hM⟩ := h.bound;exact ⟨M,fun x => hM _⟩⟩

theorem compact [TopologicalSpace A] {μ : Measure A} [IsFiniteMeasureOnCompacts μ]
    {f : A → ℝ} (h : BoundedTest f) {K : Set A} (hk : IsCompact K) : IntegrableOn f K μ := by
  let := isFiniteMeasure_restrict.mpr (hk.measure_lt_top (μ:=μ)).ne
  obtain ⟨M,hM⟩ := h.bound
  exact Integrable.of_bound h.meas.aestronglyMeasurable M (Eventually.of_forall hM)

theorem interval {f : ℝ → ℝ} (h : BoundedTest f) (a b : ℝ) : IntervalIntegrable f volume a b :=
  intervalIntegrable_iff.mpr ((h.compact isCompact_uIcc).mono_set uIoc_subset_uIcc)

end BoundedTest

def splitAtHeight (b c t : ℝ) := if c < t then t+b else t-b

theorem interval_split {f : ℝ → ℝ} (h : BoundedTest f) {l r c b : ℝ}
    (hl : l ≤ c) (hr : c ≤ r) (hb : 0 ≤ b) :
    (∫ x in Icc (l-b) (r+b), f x) =
      (∫ x in Icc l r, f (splitAtHeight b c x)) + ∫ x in Icc (-b) b, f (x+c) := by
  let g := fun t => f (splitAtHeight b c t)
  have hg : BoundedTest g := h.comp (by
    unfold splitAtHeight
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (measurable_id.add_const _) (measurable_id.sub_const _))
  have h₁ : (∫ t in l..c, g t) = ∫ t in l-b..c-b, f t := by
    rw [← intervalIntegral.integral_comp_sub_right,
      intervalIntegral.integral_of_le hl,intervalIntegral.integral_of_le hl]
    exact setIntegral_congr_fun measurableSet_Ioc (fun t ht => by
      simp only [g,splitAtHeight,ite_eq_right (not_lt.mpr ht.2)])
  have h₂ : (∫ t in c..r, g t) = ∫ t in c+b..r+b, f t := by
    rw [← intervalIntegral.integral_comp_add_right,
      intervalIntegral.integral_of_le hr,intervalIntegral.integral_of_le hr]
    exact setIntegral_congr_fun measurableSet_Ioc (fun t ht => by
      simp only [g,splitAtHeight,ite_eq_left ht.1])
  have h₃ : (∫ t in -b..b, f (t+c)) = ∫ t in c-b..c+b, f t := by
    rw [intervalIntegral.integral_comp_add_right,add_comm b c,add_comm (-b) c,sub_eq_add_neg]
  simp only [integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (show l-b ≤ r+b by linarith),
    ← intervalIntegral.integral_of_le (hl.trans hr),← intervalIntegral.integral_of_le (neg_le_self hb),
    ← intervalIntegral.integral_add_adjacent_intervals (hg.interval l c) (hg.interval c r),h₁,h₂,h₃,
    add_right_comm,intervalIntegral.integral_add_adjacent_intervals
      (h.interval (l-b) (c-b)) (h.interval (c-b) (c+b)),
    intervalIntegral.integral_add_adjacent_intervals (h.interval (l-b) (c+b)) (h.interval _ _)]

end Exterior

end Paper
end
