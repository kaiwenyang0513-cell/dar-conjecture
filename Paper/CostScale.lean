module

public import Paper.CostTests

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

/-! ## Change of scale, regularization and the lower square bound -/

theorem cost_scale (hc : 0 < c) (A : Matrix I I ℝ) (v : I → ℝ) :
    cost (c⁻¹ • A) v = ENNReal.ofReal c * cost A v := by
  have he (w : I → ℝ) :
      ENNReal.ofReal (payoff (c⁻¹ • A) v (c • w)) = ENNReal.ofReal c *
        ENNReal.ofReal (payoff A v w) := by
    rw [← ENNReal.ofReal_mul hc.le,payoff,eval,dotProduct_smul,Matrix.smul_mulVec,
      Matrix.mulVec_smul,inv_smul_smul₀ hc.ne',smul_dotProduct]
    simp only [smul_eq_mul,payoff,eval]
    congr 1
    ring1
  unfold cost
  rw [ENNReal.mul_iSup]
  apply le_antisymm
  · refine iSup_le fun w => le_trans ?_ (le_iSup
      (fun x => ENNReal.ofReal c * ENNReal.ofReal (payoff A v x)) (c⁻¹ • w))
    rw [← he,smul_inv_smul₀ hc.ne']
  refine iSup_le fun w => ?_
  rw [← he]
  exact payoff_le _ _ _

theorem cost_identity [DecidableEq I] (v : I → ℝ) :
    cost (1 : Matrix I I ℝ) v = ENNReal.ofReal (v ⬝ᵥ v) := by
  simpa only [eval,one_mulVec] using cost_image (A:=(1 : Matrix I I ℝ)) PosSemidef.one v

theorem square_le [DecidableEq I] (hc : 0 < c) (ha : A ≤ c • (1 : Matrix I I ℝ))
    (v : I → ℝ) : ENNReal.ofReal (c⁻¹ * (v ⬝ᵥ v)) ≤ cost A v := by
  refine le_trans ?_ (cost_enlarge ha v)
  have hh := cost_scale (inv_pos.mpr hc) (1 : Matrix I I ℝ) v
  rw [inv_inv,cost_identity] at hh
  rw [hh,ENNReal.ofReal_mul (inv_pos.mpr hc).le]

theorem cost_witness (ha : A.PosSemidef) (v : I → ℝ) (hf : cost A v ≠ ∞) :
    ∃ w, A *ᵥ w = v ∧ (cost A v).toReal = eval A w := by
  obtain ⟨w,rfl⟩ := (cost_range ha).mp hf
  exact ⟨w,rfl,by rw [cost_image ha,ENNReal.toReal_ofReal (eval_nonneg ha _)]⟩

theorem cost_shift (ha : A.PosSemidef) (hv : cost A v ≠ ∞) (d : I → ℝ) :
    cost A (v - A *ᵥ d) ≠ ∞ ∧
    (cost A (v - A *ᵥ d)).toReal = (cost A v).toReal - 2 * (v ⬝ᵥ d) + eval A d := by
  obtain ⟨w,rfl⟩ := (cost_range ha).mp hv
  rw [← mulVec_sub,cost_image ha,cost_image ha,ENNReal.toReal_ofReal (eval_nonneg ha _),
    ENNReal.toReal_ofReal (eval_nonneg ha _)]
  refine ⟨ENNReal.ofReal_ne_top,?_⟩
  simp only [eval,mulVec_sub,sub_dotProduct,dotProduct_sub]
  rw [swap ha.isHermitian w d,dotProduct_comm d (A *ᵥ w)]
  ring1

variable [LinearOrder I]

theorem cost_power (hc : 0 < c) (A : Matrix I I ℝ) (v : Idx I p → ℝ) :
    cost (lift p (c⁻¹ • A)) v = ENNReal.ofReal (c^p) * cost (lift p A) v := by
  rw [scale,inv_pow,cost_scale (pow_pos hc _)]

theorem regularized_cost (ha : A.PosSemidef) (hc : 0 ≤ c) (v : Idx I p → ℝ) :
    cost (lift p (A + c • 1)) v ≤ cost (lift p A) v :=
  cost_enlarge (lift_mono p ha (le_add_of_nonneg_right
    (Matrix.nonneg_iff_posSemidef.mpr (PosSemidef.one.smul hc)))) _

end Compound
end Paper
end
