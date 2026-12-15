module

public import Paper.JointEnergy
public import Paper.RadialArea

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Compound

variable {I J K : Type*}
    [Fintype I] [Fintype J] [Fintype K] {p : ℕ}

open scoped MatrixOrder

open MeasureTheory
open scoped ENNReal
variable {A B : Matrix I I ℝ} {H : Matrix I J ℝ} {R : Matrix J I ℝ} {v w : I → ℝ}
    {c : ℝ} {C : ℝ≥0∞}

/-! ## The extended inverse quadratic form in the variational limit -/

def payoff (A : Matrix I I ℝ) (v w : I → ℝ) := 2 * (v ⬝ᵥ w) - eval A w

def cost (A : Matrix I I ℝ) (v : I → ℝ) := ⨆ w, ENNReal.ofReal (payoff A v w)

theorem payoff_le (A : Matrix I I ℝ) (v w : I → ℝ) :
    ENNReal.ofReal (payoff A v w) ≤ cost A v :=
  le_iSup (fun w => ENNReal.ofReal (payoff A v w)) w

theorem cost_le_iff (h : C ≠ ∞) : cost A v ≤ C ↔ Bound A v C.toReal := by
  unfold cost
  rw [iSup_le_iff]
  exact forall_congr' fun _ => ENNReal.ofReal_le_iff_le_toReal h

theorem cost_real_le_iff (hc : 0 ≤ c) :
    cost A v ≤ ENNReal.ofReal c ↔ Bound A v c := by
  rw [cost_le_iff ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hc]

theorem cost_eq_of_bounds (hc : 0 ≤ c)
    (h : ∀ t, Bound A v t ↔ c ≤ t) : cost A v = ENNReal.ofReal c := by
  have hl := (cost_real_le_iff hc).mpr ((h c).mpr le_rfl)
  have ht := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hl
  exact hl.antisymm ((ENNReal.ofReal_le_iff_le_toReal ht).mpr
    ((h _).mp ((cost_le_iff ht).mp le_rfl)))

theorem cost_image (ha : A.PosSemidef) (v : I → ℝ) :
    cost A (A *ᵥ v) = ENNReal.ofReal (eval A v) :=
  cost_eq_of_bounds (eval_nonneg ha v) (fun _ => bound_iff ha)

theorem cost_range (ha : A.PosSemidef) : cost A v ≠ ∞ ↔ v ∈ Set.range A.mulVec := by
  constructor
  · intro h
    exact ((cost_le_iff h).mp le_rfl).range ha.isHermitian
  rintro ⟨w,rfl⟩
  rw [cost_image ha]
  exact ENNReal.ofReal_ne_top

theorem cost_enlarge (h : A ≤ B) (v : I → ℝ) : cost B v ≤ cost A v :=
  iSup_mono fun w => ENNReal.ofReal_le_ofReal (sub_le_sub_left (eval_mono h w) _)

theorem cost_pull (A : Matrix I I ℝ) (H : Matrix I J ℝ) (v : I → ℝ) :
    cost (Hᵀ*A*H) (Hᵀ *ᵥ v) ≤ cost A v := by
  by_cases h : cost A v = ∞
  · rw [h]; exact le_top
  exact (cost_le_iff h).mpr (((cost_le_iff h).mp le_rfl).pull H)

theorem cost_congr [DecidableEq I] (h : H*R = 1) (A : Matrix I I ℝ) (v : I → ℝ) :
    cost (Hᵀ*A*H) (Hᵀ *ᵥ v) = cost A v := by
  apply (cost_pull A H v).antisymm
  have hh := cost_pull (Hᵀ*A*H) R (Hᵀ *ᵥ v)
  rwa [mulVec_mulVec,← transpose_mul,h,transpose_one,one_mulVec,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,← transpose_mul,h,transpose_one,Matrix.one_mul,
    Matrix.mul_assoc,h,Matrix.mul_one] at hh

theorem cost_positive [DecidableEq I] (ha : A.PosDef) (v : I → ℝ) :
    cost A v = ENNReal.ofReal (eval A⁻¹ v) :=
  cost_eq_of_bounds (eval_nonneg ha.inv.posSemidef v) fun _ => bound_pd_iff ha

variable [LinearOrder I] [LinearOrder J]

theorem cost_lift (ha : A.PosDef) (v : Idx I p → ℝ) :
    cost (lift p A) v = ENNReal.ofReal (energy A⁻¹ v) := by
  rw [cost_positive (lift_pd p ha),energy]
  rw [show (lift p A)⁻¹ = lift p A⁻¹ from Matrix.inv_eq_left_inv (by
    rw [← mul,unit_left ha.isUnit,one])]

theorem cost_coordinate (h : H * R = 1) (A : Matrix I I ℝ) (v : Idx I p → ℝ) :
    cost (lift p (Hᵀ*A*H)) (lift p Hᵀ *ᵥ v) = cost (lift p A) v := by
  rw [mul,mul,transpose]
  exact cost_congr (R:=lift p R) (by rw [← mul,h,one]) _ _

end Compound
end Paper
end
