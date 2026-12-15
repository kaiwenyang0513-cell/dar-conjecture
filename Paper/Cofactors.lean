module

public import Paper.TopExterior

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Compound

variable {I J K : Type*} [LinearOrder I] [LinearOrder J] [LinearOrder K]
    [Fintype I] [Fintype J] [Fintype K] {p : ℕ}

open scoped MatrixOrder

variable {q : ℕ} (h : p + q = Fintype.card I)

/-! ## Density matrices in the smooth positively curved case -/

def cofactor (A : Matrix I I ℝ) := (hodge h)ᵀ * lift q A * hodge h

theorem cofactor_diagonal {v : I → ℝ} (hv : IsUnit (diagonal v)) :
    cofactor h (diagonal v) = (diagonal v).det • lift p (diagonal v)⁻¹ := by
  have hc := congrArg (fun B => (hodge h)ᵀ * B * lift p (diagonal v)⁻¹)
    (hodge_mul h (diagonal v))
  rw [← transpose,diagonal_transpose,Matrix.mul_assoc,Matrix.mul_assoc,
    ← mul,unit_right hv,one,Matrix.mul_one,Matrix.mul_smul,Matrix.smul_mul,
    hodge_orthogonal,Matrix.one_mul,← Matrix.mul_assoc] at hc
  exact hc

theorem hodge_change {T : Matrix I I ℝ} (ht : IsUnit T) :
    (lift q T)ᵀ * hodge h = T.det • (hodge h * lift p T⁻¹) := by
  have hc := congrArg (fun B => B * lift p T⁻¹) (hodge_mul h T)
  rwa [Matrix.mul_assoc,← mul,unit_right ht,one,Matrix.mul_one,Matrix.smul_mul] at hc

theorem cofactor_congruence {T : Matrix I I ℝ} (ht : IsUnit T) (A : Matrix I I ℝ) :
    cofactor h (T*A*Tᵀ) =
      T.det • T.det • ((lift p T⁻¹)ᵀ * cofactor h A * lift p T⁻¹) := by
  have ht' := congrArg Matrix.transpose (hodge_change h ht)
  rw [transpose_mul,transpose_transpose,transpose_smul,transpose_mul] at ht'
  unfold cofactor
  rw [mul,mul,transpose,Matrix.mul_assoc,Matrix.mul_assoc,hodge_change h ht,
    Matrix.mul_assoc (lift q T),← Matrix.mul_assoc (hodge h)ᵀ (lift q T),ht']
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]

theorem cofactor_eq {A : Matrix I I ℝ} (ha : A.PosDef) :
    cofactor h A = A.det • lift p A⁻¹ := by
  obtain ⟨Q,hQ,v,hv⟩ := orthogonal_diagonal ha.isHermitian
  have hu := unit_factor hQ
  have hd : (diagonal v).PosDef := hv ▸ congr_pd ha hu
  have hi : Q⁻¹ = Qᵀ := inv_eq_left_inv hQ
  have he : Q * diagonal v * Qᵀ = A := by
    rw [← hv,← Matrix.mul_assoc,← Matrix.mul_assoc,← hi,unit_right hu,
        Matrix.one_mul,Matrix.mul_assoc,unit_right hu,Matrix.mul_one]
  have hc := cofactor_congruence h hu (diagonal v)
  rw [he,cofactor_diagonal h hd.isUnit,hi,transpose,transpose_transpose,
    Matrix.mul_smul,Matrix.smul_mul,← transpose,← mul,← mul] at hc
  rw [hc,inv_congruence (A:=A) hu,hv,smul_smul,smul_smul]
  have he' := congrArg Matrix.det he
  rw [det_mul,det_mul,det_transpose] at he'
  congr 1
  rw [← he']
  ring

end Compound
end Paper
end
