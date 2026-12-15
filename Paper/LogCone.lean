module

public import Paper.Scalar
public import Paper.LogEnergy

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace SectionData

open scoped MatrixOrder

open Real Scalar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {U V X : E} {f g : E → ℝ} {q r s a b : ℝ} {m p : ℕ}

/-! ## Logarithmic homogeneity and the two choices in the minimum (§6) -/

structure Cone (S : Set E) : Prop where
  isOpen : IsOpen S
  convex : Convex ℝ S
  scale : ∀ ⦃x⦄, x ∈ S → ∀ ⦃a : ℝ⦄, 0 < a → a • x ∈ S

theorem Cone.add (h : Cone S) (hu : U ∈ S) (hv : V ∈ S) : U+V ∈ S := by
  have he := h.convex (h.scale hu (a:=2) (by norm_num)) (h.scale hv (a:=2) (by norm_num))
    (a:=1/2) (b:=1/2) (by norm_num) (by norm_num) (by norm_num)
  norm_num [smul_smul] at he
  exact he

def LogScale (S : Set E) (q : ℝ) (f : E → ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃a : ℝ⦄, 0 < a → f (a • x) = f x + q * log a

theorem normalized (hs : Cone S) (hf : ConcaveOn ℝ S f) (hd : LogScale S q f)
    (hu : U ∈ S) (hv : V ∈ S) (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    a * (f U - q*log a) + b * (f V - q*log b) ≤ f (U+V) := by
  have h := hf.2 (hs.scale hu (inv_pos.mpr ha)) (hs.scale hv (inv_pos.mpr hb)) ha.le hb.le hab
  rwa [smul_inv_smul₀ ha.ne',smul_inv_smul₀ hb.ne',hd hu (inv_pos.mpr ha),hd hv (inv_pos.mpr hb),
    log_inv,log_inv,mul_neg,mul_neg,← sub_eq_add_neg,← sub_eq_add_neg,smul_eq_mul,smul_eq_mul] at h

theorem zero_upper (hs : Cone S) (hf : ConcaveOn ℝ S f) (hd : LogScale S 0 f)
    (hu : U ∈ S) (hv : V ∈ S) : f U ≤ f (U+V) := by
  have h : Tendsto (fun t : ℝ => (1-t)*f U + t*f V) (𝓝[>] 0) (𝓝 (f U)) := by
    have hc : Continuous (fun t : ℝ => (1-t)*f U + t*f V) := by fun_prop
    simpa using (hc.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  apply le_of_tendsto h
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with t ht
  simpa only [zero_mul,sub_zero] using normalized hs hf hd hu hv
    (sub_pos.mpr ht.2) ht.1 (sub_add_cancel 1 t)

theorem positive_sum (hs : Cone S) (hf : ConcaveOn ℝ S f) (hd : LogScale S q f)
    (hu : U ∈ S) (hv : V ∈ S) (ha : 0 < a) (hb : 0 < b)
    (hu' : f U = q * log a) (hv' : f V = q * log b) :
    q * log (a+b) ≤ f (U+V) := by
  have hp := add_pos ha hb
  have hab : a/(a+b)+b/(a+b)=1 := by rw [← add_div,div_self hp.ne']
  have h := normalized hs hf hd hu hv (div_pos ha hp) (div_pos hb hp) hab
  rw [hu',hv',log_div ha.ne' hp.ne',log_div hb.ne' hp.ne',
    show q*log a-q*(log a-log (a+b))=q*log (a+b) by ring,
    show q*log b-q*(log b-log (a+b))=q*log (a+b) by ring,← add_mul,hab,one_mul] at h
  exact h

theorem logarithmic_first (hs : 1 < s) (ha : 0 < a) (hb : 0 < b) :
    log (coeff s) + (s-1)*log a + log b ≤ s*log (a+b) := by
  have hp := coeff_pos hs
  have hx := rpow_pos_of_pos ha (s-1)
  have h := log_le_log (mul_pos (mul_pos hp hx) hb) (first hs ha hb).1
  rwa [log_mul (mul_pos hp hx).ne' hb.ne',log_mul hp.ne' hx.ne',log_rpow ha,
    log_rpow (add_pos ha hb)] at h

theorem two_min (hs : Cone S) (hf : ConcaveOn ℝ S f) (hd : LogScale S q f)
    (hu : U ∈ S) (hv : V ∈ S) (hq : 0 ≤ q) (he : 1 < s) :
    q * log (coeff s) + f U + f V - s*f (U+V) ≤ (2-s)*f U := by
  rcases hq.eq_or_lt with h|h
  · subst q
    have hu' := zero_upper hs hf hd hu hv
    have hv' := zero_upper hs hf hd hv hu
    rw [add_comm V] at hv'
    linarith only [hv',mul_le_mul_of_nonneg_left hu' (sub_nonneg.mpr he.le)]
  · let a := exp (f U/q)
    let b := exp (f V/q)
    have ha : 0 < a := exp_pos _
    have hb : 0 < b := exp_pos _
    have hu' : f U = q*log a := by rw [show a = _ from rfl,log_exp,mul_div_cancel₀ _ h.ne']
    have hv' : f V = q*log b := by rw [show b = _ from rfl,log_exp,mul_div_cancel₀ _ h.ne']
    have h₁ := positive_sum hs hf hd hu hv ha hb hu' hv'
    have h₂ := mul_le_mul_of_nonneg_left (logarithmic_first he ha hb) h.le
    rw [hu',hv']
    linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (zero_lt_one.trans he).le]

end SectionData
end Paper
end
