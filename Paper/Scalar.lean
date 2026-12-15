module

public import Paper.Numerical

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper

namespace Scalar

/-! ## The open family of fixed exponents, equations (2.1) and (2.2) -/
variable {a b m v s : ℝ}

def coeff (s : ℝ) := s^s / (s-1)^(s-1)
def cost (v m s : ℝ) := v^s * m^(2-s) / coeff s

theorem coeff_pos (hs : 1 < s) : 0 < coeff s :=
  div_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hs) _) (Real.rpow_pos_of_pos (sub_pos.mpr hs) _)

/-- Sharp first AM–GM bound, including equality. -/
theorem first (hs : 1 < s) (ha : 0 < a) (hb : 0 < b) :
    coeff s * a^(s-1) * b ≤ (a+b)^s ∧
      (coeff s * a^(s-1) * b = (a+b)^s ↔ a = (s-1)*b) := by
  let r := s-1
  have hr : 0 < r := sub_pos.mpr hs
  have hs₀ := zero_lt_one.trans hs
  have hw : r/s + 1/s = 1 := by unfold r;field_simp;ring
  have hz : (r/s)*(a/r)+(1/s)*b = (a+b)/s := by field_simp
  have hg := Real.geom_mean_le_arith_mean2_weighted
    (div_pos hr hs₀).le (one_div_pos.mpr hs₀).le (div_pos ha hr).le hb.le hw
  have he := Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos
    (div_pos hr hs₀) (one_div_pos.mpr hs₀) (div_pos ha hr).le hb.le hw
  rw [hz] at hg he
  have ht := Real.rpow_le_rpow (by positivity) hg hs₀.le
  have heq := (Real.rpow_left_inj (x:=(a/r)^(r/s)*b^(1/s)) (y:=(a+b)/s)
    (by positivity) (by positivity) hs₀.ne').trans he
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul (by positivity),
    ← Real.rpow_mul hb.le,div_mul_cancel₀ _ hs₀.ne',div_mul_cancel₀ _ hs₀.ne',
    Real.rpow_one,Real.div_rpow ha.le hr.le,Real.div_rpow (by positivity) hs₀.le] at ht heq
  change s^s / r^r * a^r * b ≤ _ ∧ (s^s / r^r * a^r * b = _ ↔ a = r*b)
  rw [show s^s / r^r * a^r * b = (a^r/r^r*b)*s^s by ring]
  have h₁ := Real.rpow_pos_of_pos hs₀ s
  rw [← le_div_iff₀ h₁,← eq_div_iff h₁.ne',heq,div_eq_iff hr.ne',mul_comm b]
  exact ⟨ht,Iff.rfl⟩

theorem second (hr : 0 < s) (hc : s < 1) (ha : 0 < a) (hb : 0 < b) :
    a^s*b^(1-s) ≤ (a+b)*(1-s)^(1-s)*s^s := by
  have hc' := sub_pos.mpr hc
  have h := Real.geom_mean_le_arith_mean2_weighted hr.le hc'.le
    (div_pos ha hr).le (div_pos hb hc').le (show s+(1-s)=1 by ring)
  rw [Real.div_rpow ha.le hr.le,Real.div_rpow hb.le hc'.le,
    mul_div_cancel₀ _ hr.ne',mul_div_cancel₀ _ hc'.ne',div_mul_div_comm,
    div_le_iff₀ (by positivity)] at h
  exact h.trans_eq (by ring)

theorem cost_bound (hs : 1 < s) (hm : 0 < m) (hv : m < v) :
    m*(v-m) ≤ cost v m s ∧
      (cost v m s = m*(v-m) ↔ m = (s-1)*(v-m)) := by
  obtain ⟨h,he⟩ := first hs hm (sub_pos.mpr hv)
  rw [add_sub_cancel] at h he
  have hp := coeff_pos hs
  have hq := Real.rpow_pos_of_pos hm (2-s)
  have hi : coeff s*m^(s-1)*(v-m)*m^(2-s) = m*(v-m)*coeff s := by
    rw [mul_right_comm _ (v-m),mul_assoc (coeff s),← Real.rpow_add hm,
      show s-1+(2-s)=1 by ring,Real.rpow_one]
    ring
  unfold cost
  rw [le_div_iff₀ hp,div_eq_iff hp.ne',← hi,eq_comm,mul_left_inj' hq.ne']
  exact ⟨mul_le_mul_of_nonneg_right h hq.le,he⟩

theorem cost_cont (hm : 0 < m) (hv : 0 < v) (hs : 1 < s) : ContinuousAt (cost v m) s := by
  have hr := sub_pos.mpr hs
  have hs₀ := zero_lt_one.trans hs
  have hh : ContinuousAt (fun r : ℝ => r^r) s :=
    continuousAt_id.rpow continuousAt_id (Or.inl hs₀.ne')
  have hh' : ContinuousAt (fun r : ℝ => (r-1)^(r-1)) s :=
    (continuousAt_id.sub continuousAt_const).rpow (continuousAt_id.sub continuousAt_const)
      (Or.inl hr.ne')
  have hc : ContinuousAt coeff s := hh.div hh' (Real.rpow_pos_of_pos hr _).ne'
  exact ((continuousAt_const.rpow continuousAt_id (Or.inl hv.ne')).mul
    (continuousAt_const.rpow (continuousAt_const.sub continuousAt_id) (Or.inl hm.ne'))).div
    hc (coeff_pos hs).ne'

theorem glb (hm : 0 < m) (hv : 2*m ≤ v) :
    IsGLB (cost v m '' Ioo 1 2) (m*(v-m)) := by
  have hv' : m < v := by linarith
  refine ⟨?_,?_⟩
  · rintro _ ⟨s,hs,rfl⟩
    exact (cost_bound hs.1 hm hv').1
  intro z hz
  rcases hv.eq_or_lt with he|hlt
  · have he' := (cost_bound (by norm_num : (1:ℝ)<2) hm hv').2.mpr (by linarith)
    rw [← he']
    apply ge_of_tendsto ((cost_cont hm (hm.trans hv') (by norm_num : (1:ℝ)<2)).tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Iio (2:ℝ))))
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1:ℝ)<2)] with s hs
    exact hz (mem_image_of_mem _ hs)
  have h₁ : 0 < m/(v-m) := div_pos hm (sub_pos.mpr hv')
  have h₂ : m/(v-m) < 1 := (div_lt_one (sub_pos.mpr hv')).mpr (by linarith)
  have hs : 1+m/(v-m) ∈ Ioo (1:ℝ) 2 := ⟨by linarith,by linarith⟩
  have he := (cost_bound hs.1 hm hv').2.mpr
    (by rw [add_sub_cancel_left,div_mul_cancel₀ _ (sub_pos.mpr hv').ne'])
  exact (hz (mem_image_of_mem _ hs)).trans_eq he

theorem scalar (hm : 0 < m) (hv : 2*m ≤ v) :
    sInf (cost v m '' Ioo 1 2) = m*(v-m) :=
  (glb hm hv).csInf_eq ((nonempty_Ioo.mpr (by norm_num : (1:ℝ)<2)).image _)

end Scalar

end Paper
end
