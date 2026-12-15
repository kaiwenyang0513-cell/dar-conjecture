module

public import Paper.Annulus

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper

open ConvexVol.Radial
namespace CutFamily

/-! ## Signed volume variation and every positive integral power -/

structure Mode (Φ : ℝ → ℝ → ℝ) : Prop where
  meas : Measurable (Function.uncurry Φ)
  cont : ∀ z w, w ≠ 0 → ContinuousAt (Φ z) w
  out : ∀ z w, z < 0 → 0 < w → Φ z w = 0
  inside : ∀ z w, 0 ≤ z → w ≤ 0 → Φ z w = 0
  bounded : ∀ M : ℝ, 0 < M → ∃ B : ℝ, 0 < B ∧ ∀ z w : ℝ, (0 ≤ z → w ≤ M) → ‖Φ z w‖ ≤ B

def step (z : ℝ) := (Ici 0).indicator (fun _ => (1:ℝ)) z
def change (z w : ℝ) := step z - step (-w)
def power (j : ℕ) (z w : ℝ) := step z * (max 0 w)^j

theorem step_one {z : ℝ} (hz : 0 ≤ z) : step z = 1 := indicator_of_mem (mem_Ici.mpr hz) _
theorem step_zero {z : ℝ} (hz : z < 0) : step z = 0 := indicator_of_notMem (not_le.mpr hz) _
theorem step_meas : Measurable step := measurable_const.indicator measurableSet_Ici

theorem change_mode : Mode change := by
  refine ⟨(step_meas.comp measurable_fst).sub (step_meas.comp measurable_snd.neg),?_,?_,?_,?_⟩
  · intro z w hw
    rcases hw.lt_or_gt with h|h
    · refine (continuousAt_const (y:=step z-1)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_lt_nhds h] with v hv
      exact congrArg (step z-·) (step_one (neg_nonneg.mpr hv.le))
    refine (continuousAt_const (y:=step z-0)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds h] with v hv
    exact congrArg (step z-·) (step_zero (neg_neg_of_pos hv))
  · intro z w hz hw
    rw [change,step_zero hz,step_zero (neg_neg_of_pos hw),sub_self]
  · intro z w hz hw
    rw [change,step_one hz,step_one (neg_nonneg.mpr hw),sub_self]
  intro _ _
  refine ⟨1,zero_lt_one,?_⟩
  intro z w _
  rw [change,Real.norm_eq_abs]
  rcases le_or_gt 0 z with hz|hz <;> rcases le_or_gt 0 (-w) with hw|hw <;>
    first | rw [step_one hz] | rw [step_zero hz]
  all_goals first | rw [step_one hw];norm_num | rw [step_zero hw];norm_num

theorem power_mode {j : ℕ} (hj : 0 < j) : Mode (power j) := by
  refine ⟨(step_meas.comp measurable_fst).mul ((measurable_const.max measurable_snd).pow_const _),
    ?_,?_,?_,?_⟩
  · intro z _ _
    unfold power
    fun_prop
  · intro z w hz _
    rw [power,step_zero hz,zero_mul]
  · intro z w _ hw
    rw [power,max_eq_left hw,zero_pow hj.ne',mul_zero]
  intro M hM
  refine ⟨M^j,pow_pos hM _,?_⟩
  intro z w h
  unfold power
  rcases le_or_gt 0 z with hz|hz
  · rw [step_one hz,one_mul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (le_max_left _ _) (max_le hM.le (h hz)) _
  rw [step_zero hz,zero_mul,norm_zero]
  positivity

variable {r R h : ℝ}

theorem step_integral (hr : -R ≤ r) (hr' : r ≤ R) :
    (∫ s in Icc (-R) R, (Ici r).indicator (fun _ => (1:ℝ)) s) = R-r := by
  have he : Icc (-R) R ∩ Ici r = Icc r R := by
    ext x
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hr.trans h.1,h.2⟩,h.1⟩⟩
  rw [setIntegral_indicator measurableSet_Ici,he,setIntegral_const,smul_eq_mul,mul_one,
    Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hr')]

theorem change_integral (hR : 0 < R) (hh : 0 < h) (hr : |r| ≤ h*R) :
    (∫ s in Ioc (-R) R, change s (r-h*s)) = r/h := by
  have h₁ : -R ≤ r/h := (le_div_iff₀ hh).mpr (by linarith only [(abs_le.mp hr).1])
  have h₂ : r/h ≤ R := (div_le_iff₀ hh).mpr (by linarith only [(abs_le.mp hr).2])
  have he : (fun s => step (-(r-h*s))) = (Ici (r/h)).indicator (fun _ => (1:ℝ)) := by
    funext s
    simp [step,indicator,div_le_iff₀ hh,mul_comm h]
  have hi (a : ℝ) : IntegrableOn ((Ici a).indicator (fun _ => (1:ℝ))) (Icc (-R) R) volume :=
    (continuous_const.continuousOn.integrableOn_compact isCompact_Icc).indicator measurableSet_Ici
  rw [← integral_Icc_eq_integral_Ioc]
  change (∫ s in Icc (-R) R, step s - (fun z => step (-(r-h*z))) s) = _
  rw [he]
  unfold step
  rw [integral_sub (hi 0) (hi (r/h)),step_integral (neg_nonpos.mpr hR.le) hR.le,
    step_integral h₁ h₂]
  ring

theorem power_integral (hR : 0 < R) (hh : 0 < h) (hr : |r| ≤ h*R)
    {j : ℕ} (hj : 0 < j) :
    (∫ s in Ioc (-R) R, power j s (r-h*s)) =
      h⁻¹*((max 0 r)^(j+1)/((j:ℝ)+1)) := by
  let f := fun x : ℝ => (max 0 x)^j
  have he : (fun s => power j s (r-h*s)) = (Ici 0).indicator (fun s => f (r-h*s)) := by
    funext s
    by_cases hs : 0 ≤ s
    · simp [power,step_one hs,f,hs]
    simp [power,step_zero (lt_of_not_ge hs),hs]
  have hi : Icc (-R) R ∩ Ici 0 = Icc 0 R := by
    ext x
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨(neg_nonpos.mpr hR.le).trans h.1,h.2⟩,h.1⟩⟩
  rw [he,← integral_Icc_eq_integral_Ioc,setIntegral_indicator measurableSet_Ici,hi,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hR.le,
    intervalIntegral.integral_comp_sub_mul f hh.ne' r,mul_zero,sub_zero,smul_eq_mul]
  apply congrArg (h⁻¹ * ·)
  rw [intervalIntegral.integral_of_le (sub_le_self _ (mul_pos hh hR).le)]
  rcases le_or_gt 0 r with h'|h'
  · have hs : r-h*R ≤ 0 := sub_nonpos.mpr ((abs_le.mp hr).2)
    have hsub : Ioc (0:ℝ) r ⊆ Ioc (r-h*R) r := Ioc_subset_Ioc_left hs
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc hsub
        (by
          intro x hx
          have hx' : x ≤ 0 := not_lt.mp (fun h => hx.2 ⟨h,hx.1.2⟩)
          exact (show f x = 0 by simp [f,max_eq_left hx',zero_pow hj.ne'])),
      max_eq_right h']
    have hi' : (∫ x in Ioc 0 r, f x) = ∫ x in Ioc 0 r, x^j := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      exact congrArg (·^j) (max_eq_right hx.1.le)
    rw [hi',← intervalIntegral.integral_of_le h',integral_pow,zero_pow (Nat.succ_ne_zero _),sub_zero]
  rw [max_eq_left h'.le,zero_pow (Nat.succ_ne_zero _),zero_div]
  have hz : (∫ x in Ioc (r-h*R) r, f x) = ∫ _ in Ioc (r-h*R) r, (0:ℝ) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    simp [f,max_eq_left (hx.2.trans h'.le),zero_pow hj.ne']
  rw [hz,integral_zero]

end CutFamily

end Paper
end
