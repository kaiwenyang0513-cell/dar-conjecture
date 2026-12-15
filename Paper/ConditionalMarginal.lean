module

public import Paper.ConditionalSlices

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Triangle
open Cells
open Real Scalar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S F G : Set (E × ℝ)} {f g h : E × ℝ → ℝ} {x y : E} {u v t r a b c : ℝ} {k : ℕ}

/-! ## Continuity of marginal densities on the open projection -/

open Metric
variable (hs : Patch S f)
include hs

theorem slice_domination :
    ∃ B : ℝ → ℝ, Integrable B volume ∧ ∀ x t, ‖slice S f x t‖ ≤ B t := by
  obtain ⟨M,hM⟩ := hs.bound
  obtain ⟨R,hR⟩ := (LipschitzWith.prod_snd.isBounded_image hs.bounded).subset_closedBall 0
  let D := closedBall (0:ℝ) R
  refine ⟨D.indicator (fun _ => |M|),?_,fun x t => ?_⟩
  · apply (integrable_indicator_iff measurableSet_closedBall).mpr
    exact continuousOn_const.integrableOn_compact (isCompact_closedBall _ _)
  · rw [Real.norm_eq_abs,abs_of_nonneg (slice_nonneg hs x t)]
    by_cases ht : (x,t) ∈ S
    · have hu : t ∈ D := hR ⟨(x,t),ht,rfl⟩
      rw [slice,Set.indicator_of_mem ht,Set.indicator_of_mem hu]
      exact (hM _ ht).trans (le_abs_self _)
    · rw [slice,Set.indicator_of_notMem ht]
      exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) _

theorem slice_cont (ht : (x,t) ∈ S) :
    ContinuousAt (fun p : E × ℝ => slice S f p.1 p.2) (x,t) := by
  apply (hs.cont.continuousAt (hs.open_set.mem_nhds ht)).congr_of_eventuallyEq
  filter_upwards [hs.open_set.mem_nhds ht] with p hp
  exact Set.indicator_of_mem hp _

theorem slice_horizontal (hx : x ∈ base S) :
    ∀ᵐ t : ℝ, ContinuousAt (fun z => slice S f z t) x := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp
    ((vertical_convex hs x).addHaar_frontier volume)] with t ht
  by_cases hm : (x,t) ∈ S
  · have hh : ContinuousAt (fun z => (z,t)) x := by fun_prop
    exact (slice_cont hs hm).tendsto.comp hh.tendsto
  · have hn : (x,t) ∉ closure S := fun h => ht
      (by rw [(vertical_open hs x).frontier_eq]; exact ⟨vertical_closure hs hx h,hm⟩)
    have hb : ∀ᶠ z in 𝓝 x, (z,t) ∈ (closure S)ᶜ :=
      (continuousAt_id.prodMk_nhds continuousAt_const).eventually
        (isClosed_closure.isOpen_compl.mem_nhds hn)
    apply (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq
    exact hb.mono fun _ h => Set.indicator_of_notMem (fun he => h (subset_closure he)) _

theorem marginal_cont (hx : x ∈ base S) : ContinuousAt (marginal S f) x := by
  obtain ⟨B,hB,hb⟩ := slice_domination hs
  exact tendsto_integral_filter_of_dominated_convergence B
    (Eventually.of_forall fun y => (slice_int hs y).aestronglyMeasurable)
    (Eventually.of_forall fun y => Eventually.of_forall (hb y)) hB (slice_horizontal hs hx)

theorem marginal_patch : Patch (base S) (marginal S f) := by
  obtain ⟨B,hB,hb⟩ := slice_domination hs
  refine ⟨base_open hs,base_convex hs,base_bounded hs,hs.nonempty.image _,
    fun _ hx => (marginal_cont hs hx).continuousWithinAt,fun _ hx => marginal_pos hs hx,
    ∫ t, B t,fun x _ => ?_⟩
  exact integral_mono (slice_int hs x) hB fun t => (le_abs_self _).trans (hb x t)

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

theorem total_marginal :
    ∫ x in base S, marginal S f x ∂μ = ∫ p in S, f p ∂μ.prod volume := by
  rw [← integral_indicator hs.open_set.measurableSet,
    integral_prod _ ((hs.integrable (μ.prod volume)).integrable_indicator hs.open_set.measurableSet),
    ← integral_indicator (base_open hs).measurableSet]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ base S
  · rw [Set.indicator_of_mem hx]
    rfl
  · rw [Set.indicator_of_notMem hx]
    have ht (t : ℝ) : (x,t) ∉ S := fun ht => hx ⟨_,ht,rfl⟩
    simp only [Set.indicator_of_notMem (ht _),integral_zero]

end Triangle
end Paper
end
