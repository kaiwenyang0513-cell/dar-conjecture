module

public import Paper.LogTangents

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace SectionData

open scoped MatrixOrder

open Real Scalar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {U V X : E} {f g : E → ℝ} {q r s a b : ℝ} {m p : ℕ}

/-! ## The logarithmic estimate on a single decomposable form -/

/-- R denotes log ρ and W denotes log w. -/
def gap (m : ℕ) (s : ℝ) (R : E → ℝ) (X U V : E) : ℝ :=
  m * log (coeff s) + R U + R V - s * R (U+V) - (2-s) * R X

theorem log_estimate {R W : E → ℝ} (hs : Cone S)
    (hr : LogScale S (m:ℝ) R) (hw : LogScale S (-(p:ℝ)) W)
    (hc : ConcaveOn ℝ S (fun z => R z + W z)) (hvx : ConvexOn ℝ S W)
    (dr : DifferentiableAt ℝ R X) (dw : DifferentiableAt ℝ W X)
    (hx : X ∈ S) (hu : U ∈ S) (hv : V ∈ S) (hp : p ≤ m) (he : s ∈ Ioo (1:ℝ) 2) :
    gap m s R X U V ≤ (2-s) *
      (fderiv ℝ R X V - m + fderiv ℝ W X (V-U)) := by
  have h₁ := two_min hs hc (hr.add hw) hv hu
    (show 0 ≤ (m:ℝ) + -(p:ℝ) by rw [← sub_eq_add_neg]; exact sub_nonneg.mpr (Nat.cast_le.mpr hp)) he.1
  have h₂ := two_min hs hvx.neg hw.neg hu hv (by simp) he.1
  change _ + -W U + -W V - s * -W (U+V) ≤ (2-s) * -W U at h₂
  rw [add_comm V U] at h₁
  have ht := tangent hc (dr.hasFDerivAt.fun_add dw.hasFDerivAt).differentiableAt hx hv
  rw [(dr.hasFDerivAt.fun_add dw.hasFDerivAt).fderiv,_root_.add_apply,
    map_sub,map_sub,euler hr dr hx] at ht
  have hg := tangent (show ConcaveOn ℝ S (fun z => -W z) from hvx.neg)
    dw.hasFDerivAt.fun_neg.differentiableAt hx hu
  rw [dw.hasFDerivAt.fun_neg.fderiv,_root_.neg_apply,map_sub] at hg
  have hs' := sub_nonneg.mpr he.2.le
  unfold gap
  rw [map_sub]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left ht hs',mul_le_mul_of_nonneg_left hg hs']

omit [NormedSpace ℝ E] in
theorem gap_ratio {ρ : E → ℝ} (hs : 1 < s) (hu : 0 < ρ U) (hv : 0 < ρ V)
    (hx : 0 < ρ X) (hsum : 0 < ρ (U+V)) (m : ℕ) :
    log ((coeff s)^m * ρ U * ρ V / (ρ (U+V)^s * ρ X^(2-s))) =
      gap m s (fun x => log (ρ x)) X U V := by
  have hp := pow_pos (coeff_pos hs) m
  have h₁ := rpow_pos_of_pos hsum s
  have h₂ := rpow_pos_of_pos hx (2-s)
  rw [log_div (mul_pos (mul_pos hp hu) hv).ne' (mul_pos h₁ h₂).ne',
    log_mul (mul_pos hp hu).ne' hv.ne',log_mul hp.ne' hu.ne',log_pow,
    log_mul h₁.ne' h₂.ne',log_rpow hx,log_rpow hsum]
  unfold gap
  ring

end SectionData
end Paper
end
