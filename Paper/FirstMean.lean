module

public import Paper.MeanIntegral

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

open Equality Sections.Windows
namespace Blur
open Bochner Metric ContinuousLinearMap Quadratic
open scoped Convolution NNReal
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] [HasContDiffBump X] {μ : Measure X} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {x v : X} {f g : X → ℝ} {h : X → Y} {n : ℕ} {b c t : ℝ} {U : Set X}

/-! ## Convergence of averages in the first mean -/

variable {u : X → Y}

theorem continuous_mean (hu : Continuous u) (hc : HasCompactSupport u) (μ : Measure X)
    [μ.IsAddHaarMeasure] : Tendsto (fun n => ∫ x, ‖u x-mix μ n u x‖ ∂μ) atTop (𝓝 0) := by
  let K := closedBall (0:X) 1 + tsupport u
  have hk : IsCompact K := (isCompact_closedBall _ _).add hc
  have hs (n : ℕ) : Function.support (mix μ n u) ⊆ K := by
    apply (support_convolution_subset (lsmul ℝ ℝ)).trans
    exact Set.add_subset_add (subset_closure.trans ((supported μ n).trans
      (closedBall_subset_closedBall (upper n)))) subset_closure
  let g := K.indicator (fun _ => (1:ℝ))
  have hg : MemLp g 2 μ := by
    have := isFiniteMeasure_restrict.mpr (hk.measure_lt_top (μ:=μ)).ne
    exact (memLp_indicator_iff_restrict hk.measurableSet.nullMeasurableSet).mpr (memLp_const _)
  have hb := (continuous_limit hu hc μ).sqrt.mul_const (Real.sqrt (size μ g))
  rw [Real.sqrt_zero,zero_mul] at hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun _ => integral_nonneg fun _ => norm_nonneg _)
  intro n
  have h : MemLp u 2 μ := hu.memLp_of_hasCompactSupport hc
  refine le_trans (le_of_eq ?_) (Quadratic.cauchy (h.sub (mix_bound h n).1) hg)
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ K
  · simp [g,hx]
  have h₁ : u x = 0 := by
    by_contra hn
    exact hx ⟨0,mem_closedBall_self zero_le_one,x,subset_closure hn,zero_add _⟩
  have h₂ : mix μ n u x = 0 := by_contradiction fun hn => hx (hs n hn)
  simp [h₁,h₂]

theorem mean_limit (hu : Integrable u μ) :
    Tendsto (fun n => ∫ x, ‖u x-mix μ n u x‖ ∂μ) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun l hl =>
    Eventually.of_forall (fun _ => hl.trans_le (integral_nonneg fun _ => norm_nonneg _)),?_⟩
  intro ε he
  have hh : MemLp u (ENNReal.ofReal 1) μ := by simpa using memLp_one_iff_integrable.mpr hu
  obtain ⟨w,hc,hw,hs,_⟩ := hh.exists_hasCompactSupport_integral_rpow_sub_le
    (show (0:ℝ)<1 by norm_num) (show 0 < ε/4 by positivity)
  have h₁ : (∫ x, ‖u x-w x‖ ∂μ) ≤ ε/4 := by simpa using hw
  have h₂ : Integrable w μ := hs.integrable_of_hasCompactSupport hc
  filter_upwards [(continuous_mean hs hc μ).eventually (gt_mem_nhds (half_pos he))] with n hn
  exact (mean_estimate hu h₂ n).trans_lt (by change (∫ x, ‖w x-mix μ n w x‖ ∂μ) < ε/2 at hn; linarith)

end Blur
end Paper
end
