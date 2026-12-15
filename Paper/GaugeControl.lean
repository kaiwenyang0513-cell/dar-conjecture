module

public import Paper.PolarGauge

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

open ConvexVol.Radial Metric SupportSets CutFamily
open scoped ContDiff
namespace Sections
namespace RegularGauge
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {K L D : Set X} {u v x y : X} {s t r : ℝ}
variable {a b c d M C B η δ : ℝ} {z : X}

/-! ## Uniform control of gauge gradients from the ball summand -/

omit [FiniteDimensional ℝ X] in
theorem ratio (f : X → ℝ) (hc : 0 < c) (hl : ∀ w, c*‖w‖ ≤ f w)
    (hu : ∀ w z, |f w - f z| ≤ M*‖w-z‖) (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖(f x)⁻¹ • x - (f y)⁻¹ • y‖ * ‖x‖ ≤ ((1+M/c)/c) * ‖x-y‖ := by
  have hp := (mul_pos hc (norm_pos_iff.mpr hx)).trans_le (hl x)
  have hq := (mul_pos hc (norm_pos_iff.mpr hy)).trans_le (hl y)
  have hb : ‖(f y)⁻¹ • y‖ ≤ 1/c := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv,abs_of_pos hq, inv_mul_eq_div,
      div_le_div_iff₀ hq hc,one_mul,mul_comm]
    exact hl y
  rw [div_mul_eq_mul_div,le_div_iff₀ hc,mul_assoc,mul_comm ‖x‖]
  apply le_trans (mul_le_mul_of_nonneg_left (hl x) (norm_nonneg _))
  rw [mul_comm,← show ‖f x • ((f x)⁻¹ • x - (f y)⁻¹ • y)‖ = f x * ‖(f x)⁻¹ • x - (f y)⁻¹ • y‖ by rw [norm_smul, Real.norm_of_nonneg hp.le],smul_sub,smul_inv_smul₀ hp.ne']
  have he : x - f x • (f y)⁻¹ • y = x-y - (f x-f y) • (f y)⁻¹ • y := by
    rw [sub_smul,smul_inv_smul₀ hq.ne']; abel
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  exact (add_le_add_right (mul_le_mul (hu x y) hb (norm_nonneg _)
    ((abs_nonneg _).trans (hu x y))) _).trans_eq (by ring)

variable [Nontrivial X]

theorem control (hd : Window D) (hp : Padded D a) :
    ∃ B : ℝ, 0 < B ∧ ∀ x y : X, x ≠ 0 → y ≠ 0 →
      ‖Gauge.gradient D x - Gauge.gradient D y‖ * ‖x‖ ≤ B*‖x-y‖ := by
  obtain ⟨c,C,hc,hC,hl,_,hu⟩ := radius_bounds hd
  obtain ⟨d,hd',hf⟩ := ht_lower hd
  obtain ⟨M,hm,hg⟩ := Rotations.support_lip hd.toSolid
  have ha := hp.1
  have hg' (u v : X) : |ht D u-ht D v| ≤ M*‖u-v‖ := (hg u v).trans_eq (mul_comm _ _)
  refine ⟨((1+M/d)/d)*(((1+C/c)/c)/a),by positivity,fun x y hx hy => ?_⟩
  have h₁ := ratio (rate D) hc hl hu hx hy
  have h₂ := ratio (ht D) hd' hf hg' (Gauge.normal_ne hd hx) (Gauge.normal_ne hd hy)
  rw [Gauge.unit hd hx,mul_one] at h₂
  apply le_trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))
  rw [mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans (mul_le_mul_of_nonneg_right (Gauge.norm_control hd hp hx hy) (norm_nonneg _))
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h₁ ha.le

end RegularGauge
end Sections
end Paper
end
