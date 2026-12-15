module

public import Paper.SlabRegularity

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

variable [Nontrivial Y] {A : Set ℝ} {U T : Set X}

open Equality
variable {a b c d q : ℝ} {F G : Y → ℝ} {y : Y}

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    {f : X → ℝ} {W : Set X}

/-! ## Continuity of scalar integrals over the moving contact set -/

def moment (N : NormalChart X Y I) (K L : Set Y) (μ : Measure X) (W : Set X)
    (f : X → ℝ) (t : ℝ) :=
  ∫ x in N.domain K L t, N.mass K L (t,x) * f x ∂μ.restrict W

namespace Pair

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem confines (H : Pair K L) (ha : IsCompact A) (hi : A ⊆ Ico (0:ℝ) 1)
    (hn : gap K L N.pole ≤ 0) :
    ∃ U : Set X, IsCompact U ∧ ∀ t ∈ A, N.domain K L t ⊆ U := by
  obtain ⟨s,hs,hm⟩ := H.margin ha hi
  refine ⟨_,H.compact_region hn hs,fun t ht x hx => ?_⟩
  exact (hm _ ht _ (N.unit x) ((neg_neg_of_pos hs).trans (show 0 < height K L (t,N.u x)
    from hx)).le).le

theorem scalar_integrable (H : Pair K L) (ht : t ∈ Ico 0 1)
    (hn : gap K L N.pole ≤ 0) (hf : Continuous f) (μ : Measure X) [μ.IsAddHaarMeasure] :
    IntegrableOn (fun x => N.mass K L (t,x) * f x) (N.domain K L t) μ := by
  obtain ⟨U,hu,hh⟩ := H.confines isCompact_singleton (singleton_subset_iff.mpr ht) hn
  have hc := (H.mass_continuous N).comp
    ((continuous_const (y:=t)).prodMk (continuous_id' (X:=X)))
  exact ((hc.mul hf).continuousOn.integrableOn_compact hu).mono_set (hh _ rfl)

theorem moment_continuous (H : Pair K L) (ha : IsCompact A) (hi : A ⊆ Ico (0:ℝ) 1)
    (hn : gap K L N.pole ≤ 0) (hf : Continuous f) (W : Set X)
    (μ : Measure X) [μ.IsAddHaarMeasure] : ContinuousOn (N.moment K L μ W f) A := by
  obtain ⟨U,hu,hh⟩ := H.confines ha hi hn
  let D (z : ℝ × X) := N.mass K L z * f z.2
  let R (t : ℝ) := (N.domain K L t).indicator (fun x => D (t,x))
  have hd : Continuous D := (H.mass_continuous N).mul (hf.comp continuous_snd)
  have he : N.moment K L μ W f = fun t => ∫ x, R t x ∂μ.restrict W :=
    funext fun t => (integral_indicator (H.domain_open N t).measurableSet).symm
  obtain ⟨C,hC⟩ := (ha.prod hu).exists_bound_of_continuousOn hd.continuousOn
  let B := max C 0
  have hb : Integrable (U.indicator (fun _ => B)) (μ.restrict W) :=
    (integrable_indicator_iff hu.measurableSet).mpr
      ((continuous_const.continuousOn.integrableOn_compact (μ:=μ) hu).mono_measure
        Measure.restrict_le_self)
  rw [he]
  intro t ht
  refine continuousWithinAt_of_dominated ?_ ?_ hb ?_
  · exact Eventually.of_forall fun s => (((hd.comp
      (continuous_const.prodMk continuous_id')).measurable.indicator
        (H.domain_open N s).measurableSet)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s hs
    refine Eventually.of_forall fun x => ?_
    dsimp only [R]
    by_cases hx : x ∈ N.domain K L s
    · rw [indicator_of_mem hx,indicator_of_mem (hh s hs hx)]
      exact (hC (s,x) ⟨hs,hh s hs hx⟩).trans (le_max_left _ _)
    rw [indicator_of_notMem hx,norm_zero]
    exact indicator_nonneg (fun _ _ => le_max_right _ _) _
  filter_upwards [ae_restrict_of_ae (H.edge_null N (hi ht) μ)] with x hx
  have hc : ContinuousAt (fun s => (N.chart K L).depth (s,x)) t :=
    ((H.depth_continuous N).comp (continuous_id'.prodMk continuous_const)).continuousAt
  apply ContinuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne hx with h|h
  · apply (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hc.eventually (gt_mem_nhds h)] with s hs
    exact indicator_of_notMem (show x ∉ N.domain K L s from not_lt.mpr (le_of_lt hs)) _
  apply (hd.comp (continuous_id'.prodMk (continuous_const (y:=x)))).continuousAt.congr_of_eventuallyEq
  filter_upwards [hc.eventually (lt_mem_nhds h)] with s hs
  exact indicator_of_mem (show x ∈ N.domain K L s from hs) _

end Pair

end NormalChart
end Paper
end
