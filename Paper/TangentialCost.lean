module

public import Paper.CostScale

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

variable [LinearOrder I] [LinearOrder J]

/-! ## Inverse energy under an immersion meeting the full range of a form -/

omit [LinearOrder I] [LinearOrder J] in
theorem complete_restriction (ha : A.IsHermitian) (he : A*H*R = A) :
    Rᵀ*(Hᵀ*A*H)*R = A := by
  have hs := congrArg Matrix.transpose he
  rw [Matrix.transpose_mul,Matrix.transpose_mul,ha.isSymm.eq,← Matrix.mul_assoc] at hs
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hs,he]

theorem tangent_cost (ha : A.PosSemidef) (he : A*H*R = A) (w : Idx I p → ℝ) :
    cost (lift p (Hᵀ*A*H)) (lift p (A*H)ᵀ *ᵥ w) = ENNReal.ofReal (energy A w) := by
  have hm : (Hᵀ*A*H)*R = (A*H)ᵀ := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc A,he,Matrix.transpose_mul,
      ha.isHermitian.isSymm.eq]
  have hh := congr_psd ha H
  rw [← hm,mul p _ R,← mulVec_mulVec]
  exact (cost_image (lift_psd p hh) _).trans (by
    rw [← energy,← energy_congruence,complete_restriction ha.isHermitian he])

theorem full_cost {D : Matrix J J ℝ} (ha : A.PosSemidef) (hd : Hᵀ * A * H = D)
    (v : Idx I p → ℝ) (R : Matrix J I ℝ) (he : A * H * R = A) :
    cost (lift p D) (lift p (A * H)ᵀ *ᵥ v) = cost (lift p A) (lift p A *ᵥ v) := by
  rw [← hd,tangent_cost ha he,cost_image (lift_psd p ha),energy]

end Compound
end Paper
end
