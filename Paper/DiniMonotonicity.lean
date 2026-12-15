module

public import Paper.FirstVariationSign

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Barrier
open Bochner Real
open scoped ContDiff
variable {f : ℝ → ℝ} {s t u c σ : ℝ} {J : Set ℝ}

/-! ## From two-sided comparison and the right variation to monotonicity -/

def ReverseBound (f : ℝ → ℝ) (J : Set ℝ) (t σ : ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), t+σ*s ∈ J →
    f t ≤ (1+C*s)*f (t+σ*s)

theorem ReverseBound.below (h : ReverseBound f J t σ) (hc : c < f t) :
    ∃ b : ℝ, 0 < b ∧ ∀ s ∈ Ioo 0 b, t+σ*s ∈ J → c < f (t+σ*s) := by
  obtain ⟨C,hC,hh⟩ := h
  have hu : ContinuousAt (fun s : ℝ => (1+C*s)*c) 0 := by fun_prop
  have hv := hu.eventually (gt_mem_nhds (show (1+C*0)*c < f t by simpa using hc))
  obtain ⟨b,hb,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hh.and (hv.filter_mono nhdsWithin_le_nhds))
  refine ⟨b,hb,fun s hs hj => ?_⟩
  obtain ⟨hl,hr⟩ := he hs
  exact lt_of_mul_lt_mul_left (lt_of_lt_of_le hr (hl hj))
    (add_nonneg zero_le_one (mul_nonneg hC hs.1.le))

theorem semicontinuous (h : ∀ t ∈ J, ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ReverseBound f J t σ) :
    LowerSemicontinuousOn f J := by
  refine lowerSemicontinuousOn_iff.mpr fun t ht => lowerSemicontinuousWithinAt_iff.mpr fun c hc => ?_
  obtain ⟨a,ha,h₁⟩ := (h t ht 1 (.inl rfl)).below hc
  obtain ⟨b,hb,h₂⟩ := (h t ht (-1) (.inr rfl)).below hc
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds
    (show t-b < t by linarith) (show t < t+a by linarith)),self_mem_nhdsWithin]
    with x hx hu
  rcases lt_trichotomy x t with h'|h'|h'
  · have he : t+(-1)*(t-x) = x := by ring
    have hh := h₂ (t-x) ⟨by linarith,by linarith [hx.1]⟩ (he.symm ▸ hu)
    rwa [he] at hh
  · rwa [h']
  have he : t+1*(x-t) = x := by ring
  have hh := h₁ (x-t) ⟨by linarith,by linarith [hx.2]⟩ (he.symm ▸ hu)
  rwa [he] at hh

theorem decreasing (hf : LowerSemicontinuousOn f (Icc t u)) (htu : t ≤ u)
    (hd : ∀ v ∈ Ico t u, ∀ c : ℝ,
      (∀ᶠ s in 𝓝[>] (0:ℝ), c ≤ (f (v+s) - f v)/s) → c ≤ 0) :
    f u ≤ f t := by
  by_contra! hl
  have ht : t < u := htu.lt_of_ne (by rintro rfl; exact lt_irrefl _ hl)
  let c := (f u - f t)/(2*(u-t))
  have hc : 0 < c := div_pos (sub_pos.mpr hl) (by linarith)
  have hh : c*(u-t) = (f u-f t)/2 := by
    unfold c
    field_simp
  have hu : Continuous (fun x : ℝ => -(c*x)) := by fun_prop
  obtain ⟨v,hv,hm⟩ := LowerSemicontinuousOn.exists_isMinOn (nonempty_Icc.mpr htu)
    isCompact_Icc (hf.add hu.continuousOn.lowerSemicontinuousOn)
  have hb : v < u := hv.2.lt_of_ne fun he => by
    have he' : f v + -(c*v) ≤ f t + -(c*t) := hm (left_mem_Icc.mpr htu)
    rw [he] at he'
    linarith
  refine not_le_of_gt hc (hd v ⟨hv.1,hb⟩ c ?_)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
    (sub_pos.mpr hb))] with s hs hs'
  have hs₀ : 0 < s := hs
  have h₁ : t ≤ v+s := by linarith [hv.1]
  have h₂ : v+s ≤ u := by linarith [show s < u-v from hs']
  have hh' : f v + -(c*v) ≤ f (v+s) + -(c*(v+s)) := hm ⟨h₁,h₂⟩
  rw [le_div_iff₀ hs₀]
  linarith

theorem antitone (hj : J.OrdConnected)
    (hc : ∀ t ∈ J, ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ReverseBound f J t σ)
    (hd : ∀ t ∈ J, ∀ u ∈ J, t < u → ∀ c : ℝ,
      (∀ᶠ s in 𝓝[>] (0:ℝ), c ≤ (f (t+s) - f t)/s) → c ≤ 0) :
    AntitoneOn f J := by
  intro t ht u hu h
  have hi := hj.out ht hu
  exact decreasing ((semicontinuous hc).mono hi) h fun v hv =>
    hd v (hi ⟨hv.1,hv.2.le⟩) u hu hv.2

end Barrier
end Paper
end
