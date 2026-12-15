module

public import Paper.WeightedTransport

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

/-! ## Uniform one-sided estimates on a compact cylinder -/

omit [NormedSpace ℝ X] in
theorem tube {A : Type*} [TopologicalSpace A] {a : A} {P : A → X → Prop}
    (hk : IsCompact K) (h : ∀ x ∈ K, ∀ᶠ z in 𝓝 (a,x), P z.1 z.2) :
    ∀ᶠ b in 𝓝 a, ∀ x ∈ K, P b x := by
  let S := {z : A × X | P z.1 z.2}
  have hi : ({a} : Set A) ×ˢ K ⊆ interior S := by
    rintro ⟨b,x⟩ ⟨hb,hx⟩
    change b = a at hb
    subst b
    exact mem_interior_iff_mem_nhds.mpr (h x hx)
  obtain ⟨V,W,ho,_,hv,hw,hb⟩ := generalized_tube_lemma isCompact_singleton hk isOpen_interior hi
  filter_upwards [ho.mem_nhds (hv (mem_singleton a))] with b he x hx
  change (b,x) ∈ S
  exact interior_subset (hb (show (b,x) ∈ V ×ˢ W from ⟨he,hw hx⟩))

omit [NormedSpace ℝ X] in
theorem tube_const {P : ℝ → ℝ → X → Prop} (hk : IsCompact K)
    (h : ∀ x ∈ K, ∀ᶠ z in 𝓝 (((0:ℝ), (0:ℝ)),x), P z.1.1 z.1.2 z.2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ s in 𝓝 (0:ℝ), ∀ x ∈ K, P c s x := by
  have hh := tube (P:=fun (z : ℝ × ℝ) x => P z.1 z.2 x) hk h
  rw [nhds_prod_eq,eventually_prod_iff] at hh
  obtain ⟨p,hp,q,hq,he⟩ := hh
  obtain ⟨c,hc,hp'⟩ := ((show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin).and
    (hp.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨c,hc,hq.mono fun _ hs => he hp' hs⟩

def speed (f : ℝ × X → Y) (z : ℝ × X) := part ((1:ℝ), (0:X)) f z

theorem time_derivative (hf : DifferentiableAt ℝ f (s,x)) :
    HasDerivAt (fun r => f (r,x)) (speed f (s,x)) s :=
  hf.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x))

theorem speed_cont {z : ℝ × X} (hf : ContDiffAt ℝ 1 f z) :
    ContinuousAt (speed f) z :=
  (hf.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const

theorem cylinder (hk : IsCompact K) (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f (0,x)) :
    ∃ b : ℝ, 0 < b ∧ ∀ z ∈ Icc 0 b ×ˢ K, ContDiffAt ℝ 1 f z := by
  have he := tube (P:=fun s x => ContDiffAt ℝ 1 f (s,x)) hk
    (fun x hx => (hf x hx).eventually (by simp))
  obtain ⟨l,r,h₁,h₂⟩ := mem_nhds_iff_exists_Ioo_subset.mp he
  refine ⟨r/2,half_pos h₁.2,?_⟩
  rintro ⟨s,x⟩ ⟨⟨hs,ht⟩,hx⟩
  exact h₂ (show s ∈ Ioo l r from ⟨h₁.1.trans_le hs,ht.trans_lt (half_lt_self h₁.2)⟩) x hx

theorem cylinder_bound (hk : IsCompact K) (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f (0,x)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
      (∀ x ∈ K, ContDiffAt ℝ 1 f (s,x)) ∧
      (∀ x ∈ K, ‖f (s,x)‖ ≤ C) ∧ ∀ x ∈ K, ‖f (s,x) - f (0,x)‖ ≤ C*s := by
  obtain ⟨b,hb,he⟩ := cylinder hk hf
  have hu := (isCompact_Icc (a:=(0:ℝ)) (b:=b)).prod hk
  have hc : ContinuousOn f (Icc 0 b ×ˢ K) := fun z hz =>
    (he z hz).continuousAt.continuousWithinAt
  have hd : ContinuousOn (speed f) (Icc 0 b ×ˢ K) := fun z hz =>
    (speed_cont (he z hz)).continuousWithinAt
  obtain ⟨A,hA⟩ := hu.exists_bound_of_continuousOn hc
  obtain ⟨B,hB⟩ := hu.exists_bound_of_continuousOn hd
  refine ⟨|A|+|B|+1,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb)] with s hs ht
  have hs' : s ∈ Icc 0 b := ⟨le_of_lt hs,le_of_lt ht⟩
  refine ⟨fun x hx => he _ ⟨hs',hx⟩,fun x hx =>
    (hA _ ⟨hs',hx⟩).trans (by linarith [le_abs_self A,abs_nonneg B]),fun x hx => ?_⟩
  have hh (t : ℝ) (h : t ∈ Icc 0 b) :=
    time_derivative ((he (t,x) ⟨h,hx⟩).differentiableAt one_ne_zero)
  have hi := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t h => (hh t h).differentiableAt)
    (fun t h => (congrArg norm (hh t h).deriv).le.trans (hB _ ⟨h,hx⟩))
    (convex_Icc _ _) (left_mem_Icc.mpr hb.le) hs'
  rw [sub_zero,Real.norm_eq_abs,abs_of_pos (show 0 < s from hs)] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg A,le_abs_self B]) hs'.1)

end Barrier
end Paper
end
