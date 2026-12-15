module

public import Paper.LiftOrder

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Compound

open scoped MatrixOrder

variable {I J : Type*} [Fintype I] [Fintype J] {A B : Matrix I I ℝ}

/-! ## Simultaneous diagonalization by a single congruence -/

variable [DecidableEq I]

theorem orthogonal_diagonal (h : B.IsHermitian) :
    ∃ Q : Matrix I I ℝ, Qᵀ * Q = 1 ∧ ∃ v : I → ℝ, Qᵀ * B * Q = diagonal v := by
  let Q := (h.eigenvectorUnitary : Matrix I I ℝ)
  have hq : Qᵀ * Q = 1 := by
    simpa only [Matrix.star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self h.eigenvectorUnitary
  have he : B = Q * diagonal h.eigenvalues * Qᵀ := by
    have hv := h.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at hv
    exact hv
  refine ⟨Q,hq,h.eigenvalues,?_⟩
  calc
    _ = Qᵀ * (Q * diagonal h.eigenvalues * Qᵀ) * Q := congrArg (fun C => Qᵀ * C * Q) he
    _ = _ := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hq,Matrix.one_mul,
      Matrix.mul_assoc,hq,Matrix.mul_one]

theorem simultaneous (ha : A.PosDef) (hb : B.IsHermitian) :
    ∃ (T : Matrix I I ℝ) (v : I → ℝ), IsUnit T ∧ Tᵀ*A*T = 1 ∧ Tᵀ*B*T = diagonal v := by
  obtain ⟨M,hu,hM⟩ := gram_unit ha
  have hc : ((M⁻¹)ᵀ * B * M⁻¹).IsHermitian := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      isHermitian_conjTranspose_mul_mul M⁻¹ hb
  obtain ⟨Q,hQ,v,hv⟩ := orthogonal_diagonal hc
  refine ⟨M⁻¹ * Q,v,(isUnit_nonsing_inv_iff.mpr hu).mul (unit_factor hQ),?_,?_⟩
  · rw [hM,← Matrix.mul_assoc _ Mᵀ M,← transpose_mul,← Matrix.mul_assoc M M⁻¹ Q,
       unit_right hu,Matrix.one_mul,Matrix.mul_assoc,← Matrix.mul_assoc M,unit_right hu,
       Matrix.one_mul,hQ]
  · rw [transpose_mul]
    simpa only [Matrix.mul_assoc] using hv

theorem inv_congruence {T : Matrix I I ℝ} (ht : IsUnit T) :
    A⁻¹ = T * (Tᵀ*A*T)⁻¹ * Tᵀ := by
  have ht' := (Matrix.isUnit_transpose _).mpr ht
  rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev,← Matrix.mul_assoc T,unit_right ht,Matrix.one_mul,
    Matrix.mul_assoc,unit_left ht',Matrix.mul_one]

theorem diag_segment {T : Matrix I I ℝ} {v : I → ℝ}
    (ha : Tᵀ*A*T = 1) (hb : Tᵀ*B*T = diagonal v) (a b : ℝ) :
    Tᵀ * (a • A + b • B) * T = diagonal (fun i => a + b * v i) := by
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.smul_mul,ha,hb]
  ext i j
  by_cases h : i = j <;> simp [h]

theorem diag_segment_inv {T : Matrix I I ℝ} {v : I → ℝ} {a b : ℝ}
    (ht : IsUnit T) (ha : Tᵀ*A*T = 1) (hb : Tᵀ*B*T = diagonal v)
    (hv : ∀ i, 0 < a + b * v i) :
    (a • A + b • B)⁻¹ = T * diagonal (fun i => (a+b*v i)⁻¹) * Tᵀ := by
  rw [inv_congruence ht,diag_segment ha hb,diag_inv hv]

end Compound
end Paper
end
