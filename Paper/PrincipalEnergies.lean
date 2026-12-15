module

public import Paper.InverseConvex

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Compound

variable {I J K : Type*} [LinearOrder I] [LinearOrder J] [LinearOrder K]
    [Fintype I] [Fintype J] [Fintype K] {p : ℕ}

/-! ## Principal-coordinate expression, including every zero eigenvalue -/

theorem principal_formula {A : Matrix I I ℝ} (h : A.PosSemidef) :
    ∃ (Q : Matrix I I ℝ) (κ : I → ℝ), Qᵀ * Q = 1 ∧ Qᵀ*A*Q = diagonal κ ∧
      (∀ i, 0 ≤ κ i) ∧ ∀ p (α : Idx I p → ℝ), energy A α =
        ∑ s, ((lift p Qᵀ *ᵥ α) s)^2 * ∏ i, κ (pick s i) := by
  obtain ⟨Q,hQ,κ,hκ⟩ := orthogonal_diagonal h.isHermitian
  have hi := unit_factor hQ
  have he : Q*Qᵀ = 1 := by rw [← inv_eq_left_inv hQ,unit_right hi]
  have hd : (diagonal κ).PosSemidef := hκ ▸ congr_psd h Q
  refine ⟨Q,κ,hQ,hκ,fun i => ?_,fun p α => ?_⟩
  · simpa only [diagonal_apply_eq] using hd.diag_nonneg (i:=i)
  have ha : A = (Qᵀ)ᵀ * diagonal κ * Qᵀ := by
    rw [transpose_transpose,← hκ,← Matrix.mul_assoc Q,← Matrix.mul_assoc Q,he,
      Matrix.one_mul,Matrix.mul_assoc,he,Matrix.mul_one]
  rw [ha,energy_congruence,energy,on_diagonal,eval_diag]
  rfl

end Compound
end Paper
end
