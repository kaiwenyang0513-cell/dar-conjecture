module

public import Paper.OutwardBand

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Barrier
open Bochner Real
open scoped ContDiff
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X}
    {h : X → ℝ} {x v : X} {s t ε : ℝ}
variable {K : Set X} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : ℝ × X → Y} {u w : ℝ × X → ℝ}

/-! ## Uniform upper estimate on the ratio of transported densities -/

def ratio (ε : ℝ) (u w : ℝ × X → ℝ) (s : ℝ) (x : X) :=
  density ε (w (s,x)) / density ε (u (s,x))

theorem density_smooth (ε : ℝ) : ContDiff ℝ ∞ (density ε) := (smooth ε).pow 2

theorem density_mono (he : 0 < ε) : Monotone (density ε) :=
  fun _ _ h => pow_le_pow_left₀ (bounded _ _).1 (mono he h) 2

theorem ratio_bound (he : 0 < ε) (hu : 0 < s) {c C : ℝ} (hc : 0 < c)
    (hC : 0 ≤ C) (ht : c < s ∨ t ≤ s ∨ t < 0)
    (hh : density ε t - density ε s ≤ C) :
    density ε t / density ε s ∈ Icc 0 (1 + C/density ε c) := by
  have hp : 0 < density ε s := sq_pos_of_pos (positive he hu)
  have hp' : 0 < density ε c := sq_pos_of_pos (positive he hc)
  refine ⟨div_nonneg (sq_nonneg _) hp.le,?_⟩
  rw [div_le_iff₀ hp,add_mul,one_mul,← sub_le_iff_le_add']
  rcases ht with h|h|h
  · refine hh.trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ hp']
    exact mul_le_mul_of_nonneg_left (density_mono he h.le) hC
  · exact (sub_nonpos.mpr (density_mono he h)).trans (by positivity)
  exact (sub_nonpos.mpr (density_mono he (h.trans hu).le)).trans (by positivity)

theorem Outward.ratio_estimate (H : Outward K u w) (hk : IsCompact K) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x ∈ K,
      (0 < w (s,x) → 0 < u (s,x)) ∧
        (0 < u (s,x) → ratio ε u w s x ∈ Icc 0 (1+C*s)) := by
  obtain ⟨c,hc,hb⟩ := H.band hk
  let f := fun z => density ε (w z) - density ε (u z)
  have hd : ContDiff ℝ 1 (density ε) := (density_smooth ε).of_le (by simp)
  obtain ⟨A,hA,ha⟩ := cylinder_bound hk (f:=f) fun x hx =>
    (hd.contDiffAt.comp _ (H.target x hx)).sub (hd.contDiffAt.comp _ (H.source x hx))
  have hp : 0 < density ε c := sq_pos_of_pos (positive he hc)
  refine ⟨A/density ε c,by positivity,?_⟩
  filter_upwards [hb,ha,self_mem_nhdsWithin] with s hs ht hu x hx
  have hv := hs x hx
  refine ⟨fun h => ?_,fun h => ?_⟩
  · rcases hv with H'|H'|H'
    · exact hc.trans H'
    · exact h.trans_le H'
    exact False.elim (lt_asymm h H')
  have hh := ht.2.2 x hx
  simp only [f,← H.start x,sub_self,sub_zero,Real.norm_eq_abs] at hh
  rw [ratio,div_mul_eq_mul_div]
  exact ratio_bound he h hc (mul_nonneg hA.le (le_of_lt hu)) hv
    ((le_abs_self _).trans hh)

theorem ratio_cont (he : 0 < ε) (hu : ∀ x ∈ K, ContDiffAt ℝ 1 u (s,x))
    (hw : ∀ x ∈ K, ContDiffAt ℝ 1 w (s,x)) (hi : U ⊆ K)
    (hp : ∀ x ∈ U, 0 < u (s,x)) : ContinuousOn (ratio ε u w s) U := by
  have hd (x : X) : ContinuousAt (fun y => (s,y)) x :=
    continuousAt_const.prodMk continuousAt_id
  have hc {f : ℝ × X → ℝ} (h : ∀ x ∈ K, ContDiffAt ℝ 1 f (s,x)) :
      ContinuousOn (fun x => density ε (f (s,x))) U := fun x hx =>
    ((density_smooth ε).continuous.continuousAt.comp
      ((h x (hi hx)).continuousAt.comp (hd x))).continuousWithinAt
  exact (hc hw).div (hc hu) fun x hx => (sq_pos_of_pos (positive he (hp x hx))).ne'

end Barrier
end Paper
end
