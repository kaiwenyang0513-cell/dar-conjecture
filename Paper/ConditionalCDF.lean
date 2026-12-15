module

public import Paper.ConditionalMarginal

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

/-! ## Conditional cumulative distribution functions -/

def cum (S : Set (E × ℝ)) (f : E × ℝ → ℝ) (x : E) (u : ℝ) :=
  ∫ t in Iic u, slice S f x t

def cdf (S : Set (E × ℝ)) (f : E × ℝ → ℝ) (x : E) (u : ℝ) :=
  cum S f x u / marginal S f x

variable (hs : Patch S f)
include hs

theorem cum_cont (hx : x ∈ base S) (u : ℝ) :
    ContinuousAt (fun p : E × ℝ => cum S f p.1 p.2) (x,u) := by
  let G (p : E × ℝ) := (Iic p.2).indicator (slice S f p.1)
  have he (p : E × ℝ) : cum S f p.1 p.2 = ∫ t, G p t := (integral_indicator measurableSet_Iic).symm
  simp_rw [he]
  obtain ⟨B,hB,hb⟩ := slice_domination hs
  apply tendsto_integral_filter_of_dominated_convergence (F:=G) B
    (Eventually.of_forall fun p => ((slice_int hs p.1).indicator measurableSet_Iic).aestronglyMeasurable)
    _ hB
  · have hn : ∀ᵐ t : ℝ, t ≠ u :=
      measure_eq_zero_iff_ae_notMem.mp (measure_singleton u)
    filter_upwards [hn,slice_horizontal hs hx] with t ht h
    rcases ht.lt_or_gt with hlt|hgt
    · have ht' : ∀ᶠ p : E × ℝ in 𝓝 (x,u), t < p.2 :=
        continuous_snd.continuousAt.eventually (lt_mem_nhds hlt)
      have hc : ContinuousAt (fun p : E × ℝ => slice S f p.1 t) (x,u) :=
        h.tendsto.comp (continuous_fst.tendsto (x,u))
      exact hc.congr_of_eventuallyEq (ht'.mono fun p hp =>
        Set.indicator_of_mem (mem_Iic.mpr hp.le) _)
    · have ht' : ∀ᶠ p : E × ℝ in 𝓝 (x,u), p.2 < t :=
        continuous_snd.continuousAt.eventually (gt_mem_nhds hgt)
      exact (continuousAt_const (y:=0)).congr_of_eventuallyEq (ht'.mono fun p hp =>
        Set.indicator_of_notMem (show t ∉ Iic p.2 from not_le.mpr hp) _)
  · refine Eventually.of_forall fun p => Eventually.of_forall fun t => ?_
    dsimp only [G]
    by_cases ht : t ∈ Iic p.2
    · rw [Set.indicator_of_mem ht]
      exact hb _ _
    · rw [Set.indicator_of_notMem ht,norm_zero]
      exact (norm_nonneg _).trans (hb p.1 t)

theorem cdf_cont (hx : x ∈ base S) (u : ℝ) :
    ContinuousAt (fun p : E × ℝ => cdf S f p.1 p.2) (x,u) :=
  (cum_cont hs hx u).div
    (show ContinuousAt (fun p : E × ℝ => marginal S f p.1) (x,u) from
      (marginal_cont hs hx).tendsto.comp (continuous_fst.tendsto (x,u)))
    (marginal_pos hs hx).ne'

theorem cum_deriv (hu : u ∈ vertical S x) :
    HasDerivAt (cum S f x) (f (x,u)) u := by
  have hi := slice_int hs x
  have ht : ContinuousAt (fun t => (x,t)) u := by fun_prop
  have hc : ContinuousAt (slice S f x) u := (slice_cont hs hu).tendsto.comp ht.tendsto
  have hd := intervalIntegral.integral_hasDerivAt_right (hi.intervalIntegrable (a:=u) (b:=u))
    hi.aestronglyMeasurable.stronglyMeasurableAtFilter hc
  have he := hd.add_const (cum S f x u)
  have hv : slice S f x u = f (x,u) := Set.indicator_of_mem (show (x,u) ∈ S from hu) _
  rw [hv] at he
  apply he.congr_of_eventuallyEq
  refine Eventually.of_forall fun v => ?_
  dsimp only [cum]
  rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn,sub_add_cancel]

theorem cdf_deriv (hu : u ∈ vertical S x) :
    HasDerivAt (cdf S f x) (f (x,u) / marginal S f x) u :=
  (cum_deriv hs hu).div_const _

theorem cdf_strict (x : E) : StrictMonoOn (cdf S f x) (vertical S x) := by
  apply strictMonoOn_of_deriv_pos (vertical_convex hs x)
    (fun t ht => (cdf_deriv hs ht).continuousAt.continuousWithinAt)
  intro u hu
  have ht := interior_subset hu
  rw [(cdf_deriv hs ht).deriv]
  exact div_pos (hs.pos _ ht) (marginal_pos hs (in_base.mpr ⟨u,ht⟩))

end Triangle
end Paper
end
