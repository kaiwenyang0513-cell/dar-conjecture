module

public import Paper.DiniMonotonicity

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace ScalarFlux
open Real intervalIntegral
variable {t s u v c r ε : ℝ} {f g : ℝ → ℝ}

/-! ## A local bound for a centred support variation

We will apply the second derivative test after integrating in time.
This way only continuity of the component masses is required. -/

theorem second_test (h : ∀ q, HasDerivAt f (g q) q) (hg : HasDerivAt g c 0)
    (hz : g 0 = 0) (hm : ∀ᶠ q in 𝓝 (0:ℝ), f q ≤ f 0) : c ≤ 0 := by
  by_contra! hp
  have hd := hg.tendsto_slope_zero_right.eventually (lt_mem_nhds hp)
  simp only [zero_add,hz,sub_zero,smul_eq_mul] at hd
  obtain ⟨b,hb,he'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hd.and (hm.filter_mono nhdsWithin_le_nhds))
  have ha := half_pos hb
  obtain ⟨q,hq,he⟩ := exists_hasDerivAt_eq_slope f g ha
    (fun x _ => (h x).continuousAt.continuousWithinAt)
    (fun x _ => h x)
  have hl := pos_of_mul_pos_right (he' (show q ∈ Ioo 0 b from
    ⟨hq.1,hq.2.trans (half_lt_self hb)⟩)).1 (inv_nonneg.mpr hq.1.le)
  rw [he] at hl
  exact (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
    (he' (show b/2 ∈ Ioo 0 b from ⟨ha,half_lt_self hb⟩)).2) (sub_nonneg.mpr ha.le)).not_gt hl

def bound (F : ℝ → ℝ → ℝ) (t q c : ℝ) :=
  F t q + F t (-q) - 2*F t 0 ≤ c*q^2

theorem centered {F D : ℝ → ℝ → ℝ}
    (hd : ∀ t q, HasDerivAt (F t) (D t q) q)
    (hc : Continuous (fun z : ℝ × ℝ => D z.1 z.2))
    (hf : Continuous (fun t => F t 0)) (hp : 0 < F u 0) (hz : D u 0 = 0)
    (hb : ∀ᶠ z : ℝ × ℝ in 𝓝 (u,0), F z.1 z.2 * F z.1 (-z.2) ≤ (F z.1 0)^2)
    (he : 0 < ε) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (u,0), bound F z.1 z.2 ε := by
  let d := √(ε * (F u 0 / 2))
  have hd₀ : 0 < d := sqrt_pos_of_pos (mul_pos he (half_pos hp))
  have h₁ : ∀ᶠ z : ℝ × ℝ in 𝓝 (u,0), ‖D z.1 z.2‖ < d :=
    (hc.norm.continuousAt.eventually (gt_mem_nhds (by simpa only [hz,norm_zero] using hd₀)))
  obtain ⟨δ,hδ,h₂⟩ := Metric.eventually_nhds_iff.mp h₁
  have h₃ : ∀ᶠ t in 𝓝 u, F u 0/2 < F t 0 :=
    hf.continuousAt.eventually (lt_mem_nhds (half_lt_self hp))
  filter_upwards [hb,Metric.ball_mem_nhds _ hδ,h₃.prod_inl_nhds 0] with ⟨t,q⟩ h₄ h₅ h₆
  change F t q * F t (-q) ≤ (F t 0)^2 at h₄
  change F u 0/2 < F t 0 at h₆
  have h₇ : 0 < F t 0 := (half_pos hp).trans h₆
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,dist_zero_right] at h₅
  have hh (p : ℝ) (he' : ‖p‖ = ‖q‖) : |F t p - F t 0| ≤ d*‖q‖ := by
    have hder (w : ℝ) (hw : w ∈ Metric.ball (0:ℝ) δ) : ‖D t w‖ ≤ d :=
      (h₂ (y:=(t,w)) (by rw [Prod.dist_eq,max_lt_iff]; exact ⟨h₅.1,hw⟩)).le
    have hh := (convex_ball (0:ℝ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w _ => (hd t w).hasDerivWithinAt) hder (Metric.mem_ball_self hδ)
      (show p ∈ Metric.ball (0:ℝ) δ by rw [Metric.mem_ball,dist_zero_right,he']; exact h₅.2)
    rw [sub_zero,he'] at hh
    exact hh
  have hk : -((F t q-F t 0)*(F t (-q)-F t 0)) ≤ d*‖q‖ * (d*‖q‖) :=
    (neg_le_abs _).trans (by
      rw [abs_mul]
      exact mul_le_mul (hh q rfl) (hh (-q) (norm_neg q)) (abs_nonneg _) (mul_nonneg hd₀.le (norm_nonneg _)))
  unfold bound
  refine le_of_mul_le_mul_left ?_ h₇
  have hx : d*‖q‖ * (d*‖q‖) ≤ F t 0 * (ε*q^2) := by
    rw [← sq,mul_pow,Real.norm_eq_abs,sq_abs,show d^2 = ε*(F u 0/2) from
      sq_sqrt (mul_pos he (half_pos hp)).le,mul_comm ε,← mul_assoc (F t 0)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₆.le he.le) (sq_nonneg _)
  change F t 0 * (F t q + F t (-q) - 2*F t 0) ≤ _
  linarith only [hx,hk,h₄]

end ScalarFlux
end Paper
end
