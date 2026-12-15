module

public import Paper.CenteredVariation

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace ScalarFlux
open Real intervalIntegral
variable {t s u v c r ε : ℝ} {f g : ℝ → ℝ}

/-! ## Second variation averaged over a short time interval -/

theorem symmetric_test (hd : ∀ q, HasDerivAt f (g q) q) (h₂ : HasDerivAt g c 0)
    (hm : ∀ᶠ q in 𝓝 (0:ℝ), f q + f (-q) - 2*f 0 ≤ r*q^2) : c ≤ r := by
  let F (q : ℝ) := f q + f (-q) - r*q^2
  let G (q : ℝ) := g q + g (-q) * (-1) - r*(2*q)
  have hh (q : ℝ) : HasDerivAt F (G q) q := by
    have h₁ := (hd (-q)).comp q (hasDerivAt_id' q).neg
    have h₃ := ((hasDerivAt_id' q).pow 2).const_mul r
    simpa [F,G,Function.comp_def] using! ((hd q).add h₁).sub h₃
  have hg : HasDerivAt G (c+c*(-1)*(-1)-r*2) 0 := by
    have h₁ := (show HasDerivAt g c (-(0:ℝ)) by simpa).comp 0 (hasDerivAt_id' (0:ℝ)).neg
    have h₃ := ((hasDerivAt_id' (0:ℝ)).const_mul 2).const_mul r
    simpa [G,Function.comp_def] using! (h₂.add (h₁.mul_const (-1))).sub h₃
  have hm' : ∀ᶠ q in 𝓝 (0:ℝ), F q ≤ F 0 := by
    filter_upwards [hm] with q hq
    simp only [F,neg_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero]
    linarith
  have hz : G 0 = 0 := by simp [G]
  linarith [second_test hh hg hz hm']

def total (F : ℝ → ℝ → ℝ) (u v q : ℝ) := ∫ t in u..v, F t q

theorem integrated {F : ℝ → ℝ → ℝ} (hf : ∀ q, Continuous (fun t => F t q))
    (hu : u ≤ v) (hh : ∀ᶠ q in 𝓝 (0:ℝ), ∀ t ∈ Icc u v, bound F t q ε)
    (hd : ∀ q, HasDerivAt (total F u v) (g q) q) (h₂ : HasDerivAt g c 0) :
    c ≤ (v-u)*ε := by
  apply symmetric_test hd h₂
  filter_upwards [hh] with q hq
  have hi (p : ℝ) := (hf p).intervalIntegrable u v (μ:=volume)
  have hl := intervalIntegral.integral_mono_on hu
    (((hi q).add (hi (-q))).sub ((hi 0).const_mul 2))
    (intervalIntegrable_const (c:=ε*q^2)) hq
  rw [intervalIntegral.integral_sub ((hi q).add (hi (-q))) ((hi 0).const_mul 2),
    intervalIntegral.integral_add (hi q) (hi (-q)),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul,← mul_assoc] at hl
  exact hl

theorem short_time {F D : ℝ → ℝ → ℝ} (hd : ∀ t q, HasDerivAt (F t) (D t q) q)
    (hc : Continuous (fun z : ℝ × ℝ => D z.1 z.2))
    (hf : ∀ q, Continuous (fun t => F t q)) (hp : 0 < F u 0) (hz : D u 0 = 0)
    (hb : ∀ᶠ z : ℝ × ℝ in 𝓝 (u,0), F z.1 z.2 * F z.1 (-z.2) ≤ (F z.1 0)^2)
    (h₂ : ∀ v, ∃ g, (∀ q, HasDerivAt (total F u v) (g q) q) ∧ HasDerivAt g (f v-f u) 0)
    (he : 0 < ε) : ∀ᶠ s in 𝓝[>] (0:ℝ), f (u+s)-f u ≤ s*ε := by
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp (centered hd hc (hf 0) hp hz hb he)
  filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
  obtain ⟨g,hg,hh⟩ := h₂ (u+s)
  have hu : u ≤ u+s := le_add_of_nonneg_right hs.1.le
  conv_rhs => rw [← add_sub_cancel_left u s]
  refine integrated hf hu ?_ hg hh
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hδ] with q hq
  intro t ht
  exact h (y:=(t,q)) (by
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq]
    exact ⟨by dsimp; rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [hs.2,ht.2],hq⟩)

end ScalarFlux
end Paper
end
