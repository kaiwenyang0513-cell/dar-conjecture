module

public import Paper.GaugeControl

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

/-! ## Homogeneous second difference estimates, including the vertex -/

def Upper (f : X → ℝ) (B : ℝ) : Prop :=
  ∀ x v, (f (x+v) + f (x-v) - 2 * f x) * ‖x‖ ≤ B * ‖v‖^2

omit [FiniteDimensional ℝ X] in
theorem norm_upper : Upper (fun x : X => ‖x‖) 1 := by
  intro x v
  nlinarith [norm_add_sq_real x v,norm_sub_sq_real x v,
    sq_nonneg (‖x+v‖-‖x‖),sq_nonneg (‖x-v‖-‖x‖)]

variable [Nontrivial X]

theorem difference (hd : Window D) (hp : Padded D a) :
    ∃ B : ℝ, 0 < B ∧ Upper (rate D) B := by
  obtain ⟨B,hB,h⟩ := control hd hp
  refine ⟨2*B,by positivity,fun x v => ?_⟩
  by_cases hx : x = 0
  · rw [hx,norm_zero,mul_zero]; positivity
  have aux (y : X) : (rate D y - rate D x - ⟪Gauge.gradient D x,y-x⟫) * ‖x‖ ≤
      B * ‖y-x‖^2 := by
    by_cases hy : y = 0
    · rw [hy,rate_zero hd,zero_sub,zero_sub,inner_neg_right,Gauge.pairing hd hx,sub_self,zero_mul]
      positivity
    have hl := (le_abs_self _).trans (Gauge.remainder hd hx hy)
    rw [norm_sub_rev (Gauge.gradient D y)] at hl
    apply (mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans
    rw [mul_right_comm,sq,← mul_assoc B,norm_sub_rev y x]
    exact mul_le_mul_of_nonneg_right (h x y hx hy) (norm_nonneg _)
  have h₁ := aux (x+v)
  have h₂ := aux (x-v)
  rw [add_sub_cancel_left] at h₁
  rw [show x-v-x = -v by abel,norm_neg,inner_neg_right] at h₂
  linarith

theorem Upper.remainder (hd : Window D) (hu : Upper (rate D) B)
    (hx : x ≠ 0) (v : X) :
    (rate D (x+v) - rate D x - ⟪Gauge.gradient D x,v⟫) * ‖x‖ ≤ B * ‖v‖^2 := by
  have hh := Gauge.grad_upper hd hx (x-v)
  rw [inner_sub_right,Gauge.pairing hd hx] at hh
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) (hu x v)

end RegularGauge
end Sections
end Paper
end
