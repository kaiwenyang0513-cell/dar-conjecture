module

public import Paper.CommonTrial
public import Paper.TangentCenters
public import Paper.AveragedSupport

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

/-! ## Passing between gauges and support functions of polar bodies -/

def polarBody (D : Set X) := {x | ht D x ≤ 1}

theorem polar_window (hd : Window D) : Window (polarBody D) := by
  have hc : IsCompact (polarBody D) := by
    refine isCompact_iff_isClosed_bounded.mpr
      ⟨isClosed_le hd.continuous continuous_const,(isBounded_iff_subset_closedBall 0).mpr ?_⟩
    obtain ⟨r,hr,hh⟩ := ht_lower hd
    refine ⟨1/r,fun w hw => ?_⟩
    rw [mem_closedBall,dist_zero_right,le_div_iff₀ hr,mul_comm]
    exact (hh w).trans hw
  have hv : Convex ℝ (polarBody D) := by
    intro x hx y hy a b ha hb hab
    refine (hd.subadd _ _).trans ?_
    rw [hd.hom ha,hd.hom hb]
    exact (add_le_add (mul_le_of_le_one_right ha hx)
      (mul_le_of_le_one_right hb hy)).trans_eq hab
  have hz : (0:X) ∈ interior (polarBody D) :=
    mem_interior_iff_mem_nhds.mpr ((hd.continuous.continuousAt.eventually
      (gt_mem_nhds (show ht D 0 < 1 by rw [ht_zero hd.toSolid]; exact zero_lt_one))).mono
        fun _ hx => le_of_lt hx)
  exact ⟨⟨hc,hv,_,hz⟩,hz⟩

variable [Nontrivial X]

theorem height_polar (hd : Window D) : ht (polarBody D) = rate D := by
  apply Represents.height
  have hp := polar_window hd
  refine ⟨hp.compact,hp.convex,?_,?_⟩
  · intro x y hy
    rw [real_inner_comm]
    by_cases h : y = 0
    · rw [h,inner_zero_left]
      exact rate_nonneg hd _
    have hl := rate_le hd (normal_mem hd h) x
    rw [normalized,real_inner_smul_left,inv_mul_le_iff₀ (ht_pos hd h)] at hl
    exact hl.trans (mul_le_of_le_one_left (rate_nonneg hd x) hy)
  intro x
  obtain ⟨u,hu,he⟩ := reaches hd x
  exact ⟨u,(show ht D u = 1 from hu).le,(real_inner_comm _ _).trans he⟩

theorem involution (hd : Window D) : polarBody (polarBody D) = D := by
  ext x
  change ht (polarBody D) x ≤ 1 ↔ _
  rw [height_polar hd,rate_iff hd]

theorem rate_polar (hd : Window D) : rate (polarBody D) = ht D := by
  rw [← height_polar (polar_window hd),involution hd]

theorem radius_bounds (hd : Window D) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ (∀ x, c * ‖x‖ ≤ rate D x) ∧
      (∀ x, rate D x ≤ C * ‖x‖) ∧ ∀ x y, |rate D x-rate D y| ≤ C*‖x-y‖ := by
  obtain ⟨r,hr,hh⟩ := ht_lower (polar_window hd)
  obtain ⟨M,hm,hM⟩ := Rotations.support_lip (polar_window hd).toSolid
  rw [height_polar hd] at hh hM
  have hu (x y : X) : |rate D x-rate D y| ≤ (M+1)*‖x-y‖ := by
    rw [mul_comm]
    exact (hM x y).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (norm_nonneg _))
  refine ⟨r,M+1,hr,by positivity,hh,fun x => ?_,hu⟩
  simpa only [rate_zero hd,sub_zero,abs_of_nonneg (rate_nonneg hd x)] using hu x 0

end RegularGauge
end Sections
end Paper
end
