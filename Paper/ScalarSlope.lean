module

public import Paper.ComponentVariation

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace ScalarFlux
open Real intervalIntegral
variable {t s u v c r ε : ℝ} {f g : ℝ → ℝ}
variable {J : Type*} [Fintype J] {M : J → ℝ → ℝ} {a : J → ℝ} {b q w : ℝ}

/-! ## Brunn–Minkowski and the optimal common shift -/

def Midpoint (w b : ℝ) (M : J → ℝ → ℝ) (a : J → ℝ) (u : ℝ) :=
  ∀ᶠ z : ℝ × ℝ in 𝓝 (u,0),
    perturb w b M a z.1 z.2 * perturb w b M a z.1 (-z.2) ≤ (perturb w b M a z.1 0)^2

theorem estimate (hc : ∀ i, Continuous (M i)) (hp : 0 < perturb w b M a u 0)
    (hz : ∑ i, M i u * a i = 0) (hh : Midpoint w b M a u) (he : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), quadratic M a (u+s)-quadratic M a u ≤ s*ε := by
  refine short_time (vary hc w b a) ?_ ?_ hp ?_ hh (integrated_rate hc w b a u) he
  · unfold flux
    apply continuous_finsetSum
    intro i _
    exact ((hc i).comp (continuous_fst.add (continuous_snd.mul continuous_const))).mul
      continuous_const
  · intro q
    apply continuous_const.add
    apply continuous_finsetSum
    exact fun i _ => (primitive_continuous (hc i) b).comp (continuous_id.add continuous_const)
  simpa only [flux,zero_mul,add_zero] using hz

theorem slope (hc : ∀ i, Continuous (M i)) (hp : 0 < perturb w b M a u 0)
    (hz : ∑ i, M i u * a i = 0) (hh : Midpoint w b M a u)
    (h₁ : f u = quadratic M a u)
    (h₂ : ∀ᶠ s in 𝓝[>] (0:ℝ), f (u+s) ≤ quadratic M a (u+s))
    (hl : ∀ᶠ s in 𝓝[>] (0:ℝ), c ≤ (f (u+s)-f u)/s) : c ≤ 0 := by
  by_contra! h
  obtain ⟨s,hs,h₃,h₄,h₅⟩ := ((estimate hc hp hz hh (half_pos h)).and
    (hl.and (h₂.and self_mem_nhdsWithin))).exists
  have h₆ : 0 < s := h₅
  have hd := (le_div_iff₀ h₆).mp h₃
  linarith [mul_pos h h₆]

theorem antitone (hc : ContinuousOn f (Icc (0:ℝ) t))
    (hd : ∀ u ∈ Ioo 0 t, ∀ c : ℝ, (∀ᶠ s in 𝓝[>] (0:ℝ), c ≤ (f (u+s)-f u)/s) → c ≤ 0) :
    AntitoneOn f (Icc 0 t) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | h
  · exact le_rfl
  have hf := hc.continuousWithinAt hx
  have hk : Ioo x y ⊆ Icc (0:ℝ) t := fun _ hz => ⟨hx.1.trans hz.1.le,hz.2.le.trans hy.2⟩
  have ht := (hf.mono hk).tendsto
  have : NeBot (𝓝[Ioo x y] x) := by rw [nhdsWithin_Ioo_eq_nhdsGT h]; infer_instance
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hi : Icc z y ⊆ Icc 0 t := Icc_subset_Icc (hk hz).1 hy.2
  exact Barrier.decreasing (hc.mono hi).lowerSemicontinuousOn hz.2.le fun w hw =>
    hd w ⟨(hx.1.trans_lt hz.1).trans_le hw.1,hw.2.trans_le hy.2⟩

end ScalarFlux
end Paper
end
