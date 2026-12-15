module

public import Paper.ConditionalCDF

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

/-! ## The conditional distribution maps its interval bijectively to (0,1) -/

variable (hs : Patch S f)
include hs

omit hs [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem cdf_before (h : ∀ t ∈ vertical S x, u < t) : cdf S f x u = 0 := by
  have he : (Iic u).indicator (slice S f x) = 0 := by
    funext t
    by_cases ht : t ∈ Iic u
    · rw [Set.indicator_of_mem ht,slice,Set.indicator_of_notMem
        (show (x,t) ∉ S from fun hm => (h _ hm).not_ge ht)]
      rfl
    · exact Set.indicator_of_notMem ht _
  rw [cdf,cum,← integral_indicator measurableSet_Iic,he]
  simp only [Pi.zero_apply,integral_zero,zero_div]

theorem cdf_after (hx : x ∈ base S) (h : ∀ t ∈ vertical S x, t ≤ u) :
    cdf S f x u = 1 := by
  have he : (Iic u).indicator (slice S f x) = slice S f x := by
    funext t
    by_cases ht : t ∈ Iic u
    · exact Set.indicator_of_mem ht _
    · exact (Set.indicator_of_notMem ht _).trans
        (Set.indicator_of_notMem (show (x,t) ∉ S from fun hm => ht (h _ hm)) _).symm
  rw [cdf,cum,← integral_indicator measurableSet_Iic,he]
  exact div_self (marginal_pos hs hx).ne'

theorem cdf_range (hx : x ∈ base S) (u : ℝ) :
    cdf S f x u ∈ Icc (0:ℝ) 1 := by
  have hp := marginal_pos hs hx
  refine ⟨div_nonneg (integral_nonneg fun t => slice_nonneg hs x t) hp.le, (div_le_one hp).mpr ?_⟩
  exact integral_mono_measure (Measure.restrict_le_self) (Eventually.of_forall (slice_nonneg hs x))
    (slice_int hs x)

omit hs in
theorem sides {D : Set ℝ} (ho : IsOpen D) (hu : u ∈ D) :
    (∃ t ∈ D, t < u) ∧ (∃ t ∈ D, u < t) := by
  have h₁ : ∀ᶠ t in 𝓝[<] u, t ∈ D := mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hu)
  have h₂ : ∀ᶠ t in 𝓝[>] u, t ∈ D := mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hu)
  exact ⟨(h₁.and self_mem_nhdsWithin).exists,(h₂.and self_mem_nhdsWithin).exists⟩

theorem cdf_inside (hu : u ∈ vertical S x) : cdf S f x u ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨⟨t,ht,h₁⟩,⟨v,hv,h₂⟩⟩ := sides (vertical_open hs _) hu
  have hx := in_base.mpr ⟨u,hu⟩
  exact ⟨(cdf_range hs hx t).1.trans_lt (cdf_strict hs x ht hu h₁),
    (cdf_strict hs x hu hv h₂).trans_le (cdf_range hs hx v).2⟩

theorem vertical_of_inside (hx : x ∈ base S) (hu : cdf S f x u ∈ Ioo (0:ℝ) 1) :
    u ∈ vertical S x := by
  have h₁ : ¬ ∀ t ∈ vertical S x, u < t := fun h => hu.1.ne' (cdf_before h)
  have h₂ : ¬ ∀ t ∈ vertical S x, t ≤ u := fun h => hu.2.ne (cdf_after hs hx h)
  push Not at h₁ h₂
  obtain ⟨v,hv,hvu⟩ := h₁
  obtain ⟨w,hw,huw⟩ := h₂
  exact (vertical_convex hs x).ordConnected.out hv hw ⟨hvu,huw.le⟩

theorem quantile_exists (hx : x ∈ base S) (hr : r ∈ Ioo (0:ℝ) 1) :
    ∃ u ∈ vertical S x, cdf S f x u = r := by
  obtain ⟨R,hR⟩ := (vertical_bounded hs x).subset_closedBall 0
  have he (t) (ht : t ∈ vertical S x) : -R ≤ t ∧ t ≤ R := by
    have h := Metric.mem_closedBall.mp (hR ht)
    rw [Real.dist_eq,sub_zero] at h
    exact abs_le.mp h
  obtain ⟨t,ht⟩ := in_base.mp hx
  have hc : Continuous (cdf S f x) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    exact (cdf_cont hs hx u).tendsto.comp
      (show ContinuousAt (fun t => (x,t)) u by fun_prop).tendsto
  have hv : r ∈ Icc (cdf S f x (-R-1)) (cdf S f x R) := by
    rw [cdf_before (fun t h => (sub_lt_self _ zero_lt_one).trans_le (he t h).1),
      cdf_after hs hx (fun t h => (he t h).2)]
    exact ⟨hr.1.le,hr.2.le⟩
  obtain ⟨u,_,hu⟩ := intermediate_value_Icc
    (show -R-1 ≤ R by linarith [(he t ht).1,(he t ht).2]) hc.continuousOn hv
  exact ⟨u,vertical_of_inside hs hx (hu.symm ▸ hr),hu⟩

end Triangle
end Paper
end
