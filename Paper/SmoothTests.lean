module

public import Paper.SmoothBounds
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped Pointwise RealInnerProductSpace ContDiff NNReal
noncomputable section
namespace Paper
namespace Minors

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    {n m : ℕ} {f g ψ : X → ℝ} {x v w : X} {C : ℝ≥0}

open ContinuousLinearMap
open scoped Convolution

variable [HasContDiffBump X]

/-! ## Density of smooth compactly supported tests in L¹ -/

theorem compact_smooth (hc : HasCompactSupport f) (n : ℕ) :
    HasCompactSupport (smooth μ n f) :=
  (kernel n).hasCompactSupport_normed.convolution (lsmul ℝ ℝ) hc

theorem bound_smooth {M : ℝ} (hm : ∀ x, ‖f x‖ ≤ M) (n : ℕ) (x : X) :
    ‖smooth μ n f x‖ ≤ M := by
  rw [smooth,convolution_def]
  refine le_trans (norm_integral_le_of_norm_le
    ((kernel (X:=X) n).integrable_normed.mul_const M) ?_) ?_
  · filter_upwards with t
    rw [lsmul_apply,smul_eq_mul,norm_mul,Real.norm_of_nonneg ((kernel (X:=X) n).nonneg_normed t)]
    exact mul_le_mul_of_nonneg_left (hm _) ((kernel n).nonneg_normed _)
  rw [integral_mul_const,ContDiffBump.integral_normed,one_mul]

theorem l1_limit (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun n => ∫ x, ‖f x - smooth μ n f x‖ ∂μ) atTop (𝓝 0) := by
  let K := closedBall (0:X) 1 + tsupport f
  have hk : IsCompact K := (isCompact_closedBall _ _).add hc
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuous hf
  have hs (n : ℕ) : Function.support (smooth μ n f) ⊆ K := by
    apply (support_convolution_subset (lsmul ℝ ℝ)).trans
    refine Set.add_subset_add ?_ subset_closure
    rw [ContDiffBump.support_normed_eq]
    exact ball_subset_closedBall.trans (closedBall_subset_closedBall
      (div_le_self zero_le_one (le_add_of_nonneg_left (Nat.cast_nonneg n))))
  have hz : ∫ _ : X, (0:ℝ) ∂μ = 0 := integral_zero _ _
  rw [← hz]
  apply tendsto_integral_of_dominated_convergence (K.indicator (fun _ => M+M))
  · intro n
    exact (hf.sub (smooth_all hf n).continuous).norm.aestronglyMeasurable
  · exact (integrable_indicator_iff hk.measurableSet).mpr
      (continuousOn_const.integrableOn_compact hk)
  · intro n
    filter_upwards with x
    by_cases hx : x ∈ K
    · rw [Real.norm_of_nonneg (norm_nonneg _),indicator_of_mem hx]
      exact (norm_sub_le _ _).trans (add_le_add (hM _) (bound_smooth hM _ _))
    have h₁ : f x = 0 := by
      by_contra hn
      exact hx ⟨0,mem_closedBall_self zero_le_one,x,subset_closure hn,zero_add _⟩
    have h₂ : smooth μ n f x = 0 := by_contradiction fun hn => hx (hs n hn)
    rw [indicator_of_notMem hx,h₁,h₂,sub_zero,norm_zero,norm_zero]
  filter_upwards with x
  simpa using (tendsto_const_nhds (x:=f x) |>.sub (smooth_limit (μ:=μ) hf x)).norm

theorem smooth_test (hf : Integrable f μ) {ε : ℝ} (he : 0 < ε) :
    ∃ g : X → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ ∫ x, ‖f x-g x‖ ∂μ ≤ ε := by
  obtain ⟨g,hg,h₀,hc,hi⟩ := hf.exists_hasCompactSupport_integral_sub_le (half_pos he)
  obtain ⟨n,hn⟩ := ((l1_limit (μ:=μ) hc hg).eventually (gt_mem_nhds (half_pos he))).exists
  have hs := (smooth_all (μ:=μ) hc n).continuous.integrable_of_hasCompactSupport
    (μ:=μ) (compact_smooth hg n)
  refine ⟨_,smooth_all (μ:=μ) hc n,compact_smooth hg n,?_⟩
  have hh := integral_mono (hf.sub hs).norm ((hf.sub hi).norm.add (hi.sub hs).norm)
    (fun x => norm_sub_le_norm_sub_add_norm_sub (f x) (g x) (smooth μ n g x))
  simp only [Pi.add_apply] at hh
  rw [integral_add (hf.sub hi).norm (hi.sub hs).norm] at hh
  exact hh.trans ((add_le_add h₀ hn.le).trans_eq (add_halves ε))

end Minors
end Paper
end
