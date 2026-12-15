module

public import Paper.Scalar

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {K L D : Set X} {μ : Measure X} [μ.IsAddHaarMeasure]

local notation "d" => Module.finrank ℝ X

namespace Growth
open Scalar Real
variable {s a b c p q L₁ A B C J δ γ t : ℝ} {n l : ℕ}

/-! ## Section 6. The strict margin from a change of intercept -/

def Scales (s a b C : ℝ) :=
  ∀ z : ℝ, 0 < z → coeff s^(1/s) * z^(1/s) * C ≤ a+z*b

theorem Scales.raised (h : Scales s a b C) (hs : 1 < s) (hc : 0 < C)
    {z : ℝ} (hz : 0 < z) :
    coeff s * z * C^s ≤ (a+z*b)^s := by
  have hp := coeff_pos hs
  have h₀ := zero_lt_one.trans hs
  have hr := rpow_le_rpow (by positivity) (h z hz) h₀.le
  rwa [mul_rpow (by positivity) hc.le,mul_rpow (by positivity) (by positivity),
    ← rpow_mul hp.le,← rpow_mul hz.le,div_mul_cancel₀ _ h₀.ne',rpow_one,rpow_one] at hr

theorem Scales.positive (h : Scales s a b C) (hs : 1 < s) (hb : 0 < b) (hc : 0 < C) :
    0 < a := by
  have hr := sub_pos.mpr hs
  have hp := coeff_pos hs
  by_contra! ha
  have ht : Tendsto (fun z : ℝ => z^(s-1)*b^s) (𝓝[>] 0) (𝓝 0) := by
    have hu := (continuousAt_id (x:=(0:ℝ))).rpow_const (p:=s-1) (Or.inr hr.le)
    simpa only [id_eq,zero_rpow hr.ne',zero_mul] using
      (hu.tendsto.mul_const (b^s)).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have hn : coeff s*C^s ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : 0 < z := hz
    apply le_of_mul_le_mul_left _ hz'
    have h₁ := h z hz'
    have h₂ := (h.raised hs hc hz').trans (rpow_le_rpow ((by positivity : 0 ≤
      coeff s^(1/s)*z^(1/s)*C).trans h₁) (add_le_of_nonpos_left ha) (zero_lt_one.trans hs).le)
    rw [rpow_sub_one hz'.ne',← mul_assoc z (z^s/z),mul_div_cancel₀ _ hz'.ne']
    rwa [mul_rpow hz'.le hb.le,mul_comm (coeff s),mul_assoc] at h₂
  exact hn.not_gt (by positivity)

theorem Scales.optimize (h : Scales s a b C) (hs : 1 < s) (hb : 0 < b) (hc : 0 < C) :
    C^s ≤ a^(s-1)*b := by
  have ha := h.positive hs hb hc
  let z := a/((s-1)*b)
  have hr := sub_pos.mpr hs
  have hz : 0 < z := by unfold z; positivity
  have he : a = (s-1)*(z*b) := by unfold z;field_simp
  have ht := h.raised hs hc hz
  rw [← (first hs ha (mul_pos hz hb)).2.mpr he] at ht
  apply le_of_mul_le_mul_left _ (mul_pos (coeff_pos hs) hz)
  exact ht.trans_eq (by ring)

theorem margin_ratio (hs : s ∈ Ioo (1:ℝ) 2) (hp : 0 < p) (hq : 0 < q)
    (hl : 0 < L₁) (hb : 0 < B) (hc : 0 < C) (hj : 0 < J)
    (he : Scales s (A/p-L₁*J) (B/q) C) (n : ℕ) :
    coeff s^n*p*q*L₁^(2-s) / ((2-s)^(2-s)*(s-1)^(s-1)) ≤
      coeff s^n*A*B / (C^s*J^(2-s)) := by
  have hr := sub_pos.mpr hs.1
  have h₀ := sub_pos.mpr hs.2
  have hh := coeff_pos hs.1
  have hx := he.positive hs.1 (div_pos hb hq) hc
  have h₁ := he.optimize hs.1 (div_pos hb hq) hc
  have h₂ := second hr (show s-1 < 1 by linarith [hs.2]) hx (mul_pos hl hj)
  rw [sub_add_cancel,show 1-(s-1)=2-s by ring,mul_rpow hl.le hj.le] at h₂
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h₃ : C^s * (L₁^(2-s)*J^(2-s)) ≤ A/p*(2-s)^(2-s)*(s-1)^(s-1)*(B/q) :=
    (mul_le_mul_of_nonneg_right h₁ (show 0 ≤ L₁^(2-s)*J^(2-s) by positivity)).trans
    (by rw [mul_right_comm _ (B/q)]; exact mul_le_mul_of_nonneg_right h₂ (div_pos hb hq).le)
  have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ coeff s^n*p*q by positivity)
  convert h₄ using 1 <;> field_simp

end Growth

end Paper
end
