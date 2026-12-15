module

public import Paper.KernelLimits

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Blur
open Quadratic Bochner Metric ContinuousLinearMap
open scoped Convolution ContDiff
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {f g : X → Y} {x v : X} {r : ℝ} {n : ℕ} {K U : Set X}

variable [HasContDiffBump X]

/-! ## Smooth compact functions approximate square integrable data -/

theorem dense (h : MemLp f 2 μ) {ε : ℝ} (he : 0 < ε) :
    ∃ g : X → Y, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ size μ (f-g) < ε := by
  have hh : MemLp f (ENNReal.ofReal 2) μ := by simpa
  obtain ⟨u,hc,hu,hs,hi⟩ := hh.exists_hasCompactSupport_integral_rpow_sub_le
    (show (0:ℝ)<2 by norm_num) (show 0 < ε/4 by positivity)
  have h₁ : size μ (f-u) ≤ ε/4 := by simpa [size] using hu
  have hi' : MemLp u 2 μ := by simpa using hi
  obtain ⟨n,hn⟩ := ((continuous_limit hs hc μ).eventually (gt_mem_nhds
    (show 0 < ε/4 by positivity))).exists
  refine ⟨_,mix_smooth (μ:=μ) hs.locallyIntegrable n,mix_compact hc μ n,?_⟩
  have ht := size_add (h.sub hi') (hi'.sub (mix_bound hi' n).1)
  rw [sub_add_sub_cancel] at ht
  linarith

omit [NormedSpace ℝ Z] [CompleteSpace Z] in
theorem by_density {T : ℕ → (X → Y) → X → Z} {C : ℝ} (hf : MemLp f 2 μ) (hC : 0 < C)
    (hs : ∀ n g h, MemLp g 2 μ → MemLp h 2 μ → T n (g-h) = T n g - T n h)
    (hb : ∀ n g, MemLp g 2 μ → MemLp (T n g) 2 μ ∧ size μ (T n g) ≤ C * size μ g)
    (hc : ∀ g, ContDiff ℝ ∞ g → HasCompactSupport g →
      Tendsto (fun n => size μ (T n g)) atTop (𝓝 0)) :
    Small μ (fun n => T n f) := by
  refine ⟨fun n => (hb n f hf).1,tendsto_order.mpr ⟨fun l hl =>
    Eventually.of_forall (fun _ => hl.trans_le (pos _ _)),?_⟩⟩
  intro ε he
  obtain ⟨g,hg,hk,he'⟩ := dense hf (show 0 < ε/4/C by positivity)
  have hi : MemLp g 2 μ := hg.continuous.memLp_of_hasCompactSupport (μ:=μ) (p:=2) hk
  have hh : C*size μ (f-g) < ε/4 := by rw [mul_comm];exact (lt_div_iff₀ hC).mp he'
  filter_upwards [(hc g hg hk).eventually (gt_mem_nhds (show 0 < ε/4 by positivity))] with n hn
  have hu := size_add (hb n _ (hf.sub hi)).1 (hb n g hi).1
  rw [hs n _ _ hf hi,sub_add_cancel] at hu
  have ht := (hb n _ (hf.sub hi)).2.trans_lt hh
  rw [hs n _ _ hf hi] at ht
  linarith

omit [CompleteSpace Y] in
theorem mix_sub (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (n : ℕ) :
    mix μ n (f-g) = mix μ n f - mix μ n g := by
  ext x
  rw [Pi.sub_apply,formula,formula,formula]
  simp only [Pi.sub_apply,smul_sub]
  exact integral_sub ((compact μ n).convolutionExists_left (lsmul ℝ ℝ)
    (smooth μ n).continuous (hf.locallyIntegrable (by norm_num)) x)
    ((compact μ n).convolutionExists_left (lsmul ℝ ℝ)
    (smooth μ n).continuous (hg.locallyIntegrable (by norm_num)) x)

theorem approximation (hf : MemLp f 2 μ) :
    Small μ (fun n => f - mix μ n f) := by
  apply by_density (T:=fun n g => g-mix μ n g) hf (show (0:ℝ)<4 by norm_num)
  · intro n g h hg hh
    rw [mix_sub hg hh]
    abel
  · intro n g hg
    obtain ⟨hi,hb⟩ := mix_bound hg n
    exact ⟨hg.sub hi,(size_sub hg hi).trans (by linarith)⟩
  exact fun g hg hk => continuous_limit hg.continuous hk μ

end Blur
end Paper
end
