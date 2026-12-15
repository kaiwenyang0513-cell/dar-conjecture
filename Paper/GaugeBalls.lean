module

public import Paper.GaugeDifference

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

/-! ## A uniform inner ball from the upper bound on second differences -/

omit [FiniteDimensional ℝ X] in
theorem ball_step (hB : 0 < B) (hu : ‖u‖ = 1) (hv : ‖v‖ ≤ (2*B)⁻¹) :
    ⟪u,v - (2*B)⁻¹ • u⟫ ≤ -(B*‖v - (2*B)⁻¹ • u‖^2) := by
  let r := (2*B)⁻¹
  have hr : 0 < r := by unfold r; positivity
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : 0 < (2:ℝ)) hr)
  have he : 2*r*B = 1 := by unfold r; field_simp
  rw [mul_neg,← mul_assoc (2*r) B,he,one_mul]
  change 2*r * ⟪u,v-r • u⟫ ≤ -‖v-r • u‖ ^ 2
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,norm_sub_sq_real,
    norm_smul,Real.norm_eq_abs,abs_of_pos hr,hu,real_inner_smul_right,real_inner_comm v u]
  nlinarith [(sq_le_sq₀ (norm_nonneg v) hr.le).mpr hv]

variable [Nontrivial X]

theorem balls (hd : Window D) (hB : 0 < B) (hu : Upper (rate D) B) :
    Padded D (2*B)⁻¹ := by
  apply padded_of_centers hd.toSolid (by positivity)
  intro x hx
  let u := Gauge.normal D x
  have he := (Gauge.edge hd).mp hx
  have hn : x ≠ 0 := by rintro rfl; rw [rate_zero hd] at he; norm_num at he
  have hν : ‖u‖ = 1 := Gauge.unit hd hn
  have ht' : ht D u ≤ ‖x‖ := by
    rw [← (Gauge.normal_face hd hx).2]
    exact (real_inner_le_norm _ _).trans_eq (by rw [Gauge.unit hd hn,one_mul])
  have hh : 0 < ht D u := ht_pos hd (Gauge.normal_ne hd hn)
  refine ⟨x - (2*B)⁻¹ • u,fun v hv => ?_,?_⟩
  · let w := v - (2*B)⁻¹ • u
    have hb : ⟪u,w⟫ ≤ -(B*‖w‖^2) := ball_step hB hν hv
    have hs : ⟪Gauge.gradient D x,w⟫ * ‖x‖ ≤ -(B*‖w‖^2) := by
      change ⟪(ht D u)⁻¹ • u,w⟫ * ‖x‖ ≤ _
      rw [real_inner_smul_left,mul_assoc,inv_mul_le_iff₀ hh,mul_comm (ht D u)]
      exact (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans
        (mul_le_mul_of_nonpos_left ht' (neg_nonpos.mpr (by positivity)))
    rw [show x - (2*B)⁻¹ • u + v = x+w by unfold w; abel,← rate_iff hd]
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hn)
    have h := hu.remainder hd hn w
    rw [he] at h
    linarith
  rw [sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),hν,mul_one]

end RegularGauge
end Sections
end Paper
end
