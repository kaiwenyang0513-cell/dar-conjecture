module

public import Paper.BoundaryWeight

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

/-! ## Exhaustion by compactly supported cutoffs -/

def profile (n : ℕ) (s : ℝ) := smoothTransition (((n:ℝ)+1)*s-1)

theorem profile_smooth (n : ℕ) : ContDiff ℝ ∞ (profile n) :=
  smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem profile_range (n : ℕ) (s : ℝ) : profile n s ∈ Icc (0:ℝ) 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

theorem profile_end (hs : 0 < s) : ∀ᶠ n in atTop, profile n =ᶠ[𝓝 s] fun _ => 1 := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop (2/s))] with n hn'
  have hn : 1 < ((n:ℝ)+1)*s-1 := by linarith [(div_lt_iff₀ hs).mp hn']
  have hh : Continuous (fun s : ℝ => ((n:ℝ)+1)*s-1) :=
    (continuous_const.mul continuous_id).sub continuous_const
  filter_upwards [hh.continuousAt.eventually (lt_mem_nhds hn)] with t ht
  exact smoothTransition.one_of_one_le ht.le

theorem profile_rate :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (s : ℝ), |s * deriv (profile n) s| ≤ C := by
  have hd : ContDiff ℝ 1 smoothTransition := smoothTransition.contDiff
  have hc : Continuous (fun r => (r+1) * deriv smoothTransition r) :=
    (continuous_id.add continuous_const).mul (hd.continuous_deriv le_rfl)
  obtain ⟨M,hM⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn hc.continuousOn
  have hb (r : ℝ) : |(r+1) * deriv smoothTransition r| ≤ |M|+1 := by
    by_cases h : r ∈ Icc (0:ℝ) 1
    · exact (hM r h).trans (by linarith [le_abs_self M])
    obtain ⟨b,hb⟩ : ∃ b, smoothTransition =ᶠ[𝓝 r] fun _ => b := by
      by_cases hr : r < 0
      · exact ⟨0,(eventually_lt_nhds hr).mono fun _ ht => smoothTransition.zero_of_nonpos ht.le⟩
      have ht : 1 < r := lt_of_not_ge fun hu => h ⟨not_lt.mp hr,hu⟩
      exact ⟨1,(eventually_gt_nhds ht).mono fun _ hu => smoothTransition.one_of_one_le hu.le⟩
    rw [hb.deriv_eq,deriv_const',mul_zero,abs_zero]
    positivity
  refine ⟨|M|+1,by positivity,fun n s => ?_⟩
  have he := (((hasDerivAt_id' s).const_mul ((n:ℝ)+1)).sub_const 1)
  have hh := ((hd.differentiable one_ne_zero _).hasDerivAt).comp s he
  have hu : deriv (profile n) s =
      deriv smoothTransition (((n:ℝ)+1)*s-1)*((n:ℝ)+1) := by
    simpa [profile,Function.comp_def] using! hh.deriv
  rw [hu]
  convert hb (((n:ℝ)+1)*s-1) using 2
  ring

def cut (U : Set X) (h : X → ℝ) (n : ℕ) := U.indicator (profile n ∘ h)

namespace Defining
variable (H : Defining U h)

theorem near (H : Defining U h) (n : ℕ) (hx : x ∈ U) :
    cut U h n =ᶠ[𝓝 x] profile n ∘ h :=
  (H.opened.eventually_mem hx).mono fun _ hy => indicator_of_mem hy _

theorem sub (H : Defining U h) (n : ℕ) : tsupport (cut U h n) ⊆ U := by
  intro x hx
  by_contra he
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
  by_cases hc : x ∈ closure U
  · have hm := (H.regular x hc).continuousAt
    have ht : ((n:ℝ)+1)*h x - 1 < 0 := by
      have hh := le_of_not_gt (mt (H.edge x hc) he)
      linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (n:ℝ)+1 by positivity) hh]
    filter_upwards [((continuousAt_const.mul hm).sub continuousAt_const).eventually
      (gt_mem_nhds ht)] with y hy
    by_cases hu : y ∈ U
    · exact (indicator_of_mem hu _).trans (smoothTransition.zero_of_nonpos hy.le)
    exact indicator_of_notMem hu _
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hc] with y hy
  exact indicator_of_notMem (mt (@subset_closure _ _ U y) hy) _

theorem cutoff_smooth (H : Defining U h) (n : ℕ) : ContDiff ℝ ∞ (cut U h n) :=
  Field.localize _ (S:=U) (fun x hx =>
    ((profile_smooth n).contDiffAt.comp _ (H.regular x (subset_closure hx))).congr_of_eventuallyEq
      (H.near n hx)) (H.sub n)

theorem compact_cut (H : Defining U h) (n : ℕ) : HasCompactSupport (cut U h n) :=
  H.compact.of_isClosed_subset (isClosed_tsupport _) ((H.sub n).trans subset_closure)

theorem eventually_one (H : Defining U h) (hx : x ∈ U) :
    ∀ᶠ n in atTop, cut U h n =ᶠ[𝓝 x] fun _ => 1 := by
  filter_upwards [profile_end (H.pos x hx)] with n hn
  exact (H.near n hx).trans (hn.comp_tendsto (H.regular x (subset_closure hx)).continuousAt)

theorem cut_part (H : Defining U h) (n : ℕ) (hx : x ∈ U) (v : X) :
    part v (cut U h n) x = deriv (profile n) (h x) * part v h x := by
  have he := (((profile_smooth n).differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x
    ((H.regular x (subset_closure hx)).differentiableAt (by simp)).hasFDerivAt)
  rw [part,(H.near n hx).fderiv_eq,he.fderiv,_root_.smul_apply,smul_eq_mul]
  rfl

end Defining

end Barrier
end Paper
end
