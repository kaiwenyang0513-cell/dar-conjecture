module

public import Paper.SquareProducts
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Quadratic
open scoped ContDiff
variable {X Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [MeasurableSpace X] {μ : Measure X} {f g : X → Y} {a : ℕ → X → Y} {b : ℕ → X → Z}

/-! ## Realizing the completion of trial forms by measurable functions -/
omit [NormedSpace ℝ Y]

theorem toLp_norm (h : MemLp f 2 μ) :
    ‖h.toLp f‖ = Real.sqrt (size μ f) := by
  rw [Lp.norm_toLp,toReal_eLpNorm,lpNorm_eq_integral_norm_rpow_toReal
    (by norm_num) (by norm_num) h.aestronglyMeasurable,Real.sqrt_eq_rpow]
  simp [size]

theorem toLp_dist (h : MemLp f 2 μ) (hk : MemLp g 2 μ) :
    dist (h.toLp f) (hk.toLp g) = Real.sqrt (size μ (f-g)) := by
  rw [dist_eq_norm,← MemLp.toLp_sub,toLp_norm]

theorem complete [CompleteSpace Y] (ha : ∀ n, MemLp (a n) 2 μ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, size μ (a m - a n) < ε) :
    ∃ f, MemLp f 2 μ ∧ Small μ (fun n => f - a n) := by
  let u := fun n => (ha n).toLp (a n)
  have hc : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε he
    obtain ⟨N,hn⟩ := h (ε^2) (sq_pos_of_pos he)
    refine ⟨N,fun m hm n hN => ?_⟩
    unfold u
    rw [toLp_dist,Real.sqrt_lt' he]
    exact hn _ hm _ hN
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨v,Lp.memLp v,fun n => (Lp.memLp v).sub (ha n),?_⟩
  have ht := (tendsto_iff_dist_tendsto_zero.mp hv).pow 2
  rw [zero_pow two_ne_zero] at ht
  apply ht.congr'
  filter_upwards with n
  dsimp only [u]
  rw [dist_comm,← Lp.toLp_coeFn v (Lp.memLp v),toLp_dist,Real.sq_sqrt (pos _ _)]
  exact integral_congr_ae (((Lp.memLp v).coeFn_toLp).mono fun x hx => by simp only [Pi.sub_apply,hx])

end Quadratic
end Paper
end
