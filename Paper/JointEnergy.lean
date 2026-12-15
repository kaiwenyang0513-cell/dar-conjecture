module

public import Paper.InversePull
public import Paper.InverseConvex

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Compound

variable {I J K : Type*} [LinearOrder I] [LinearOrder J] [LinearOrder K]
    [Fintype I] [Fintype J] [Fintype K] {p : ℕ}

open scoped MatrixOrder

/-! ## Exterior pullbacks of the joint space-time density -/

variable {A B : Matrix I I ℝ} {H : Matrix I J ℝ} {R : Matrix J I ℝ}
    {z : Idx I p → ℝ} {c : ℝ}

theorem joint_bound (hh : H * R = 1) :
    Bound (lift p (Hᵀ*A*H)) (lift p Hᵀ *ᵥ z) c ↔ Bound (lift p A) z c := by
  rw [mul,mul,transpose]
  exact bound_pull_iff (R:=lift p R) (by rw [← mul,hh,one])

theorem spatial_bound {D : Matrix J J ℝ} {ω : Idx J p → ℝ} (h : Bound (lift p D) ω c)
    (R : Matrix J I ℝ) : Bound (lift p (Rᵀ*D*R)) (lift p Rᵀ *ᵥ ω) c := by
  rw [mul,mul,transpose]
  exact h.pull (lift p R)

theorem regularized (ha : A.PosSemidef) (h : Bound (lift p A) z c)
    {η : ℝ} (hη : 0 ≤ η) : Bound (lift p (A + η • (1 : Matrix I I ℝ))) z c := by
  exact h.enlarge (lift_mono p ha (le_add_of_nonneg_right
    (Matrix.nonneg_iff_posSemidef.mpr (PosSemidef.one.smul hη))))

theorem pull_slope (H : Matrix I J ℝ) (A : Matrix I I ℝ) (d : Idx J p → ℝ) :
    lift p (A * H)ᵀ *ᵥ (lift p H *ᵥ d) = lift p (Hᵀ*Aᵀ*H) *ᵥ d := by
  rw [mulVec_mulVec,← mul,transpose_mul]

theorem energy_on_section (H : Matrix I J ℝ) (A : Matrix I I ℝ) (d : Idx J p → ℝ) :
    energy (Hᵀ*A*H) d = energy A (lift p H *ᵥ d) := by
  rw [energy,mul,mul,transpose,eval_congr,energy]

end Compound
end Paper
end
