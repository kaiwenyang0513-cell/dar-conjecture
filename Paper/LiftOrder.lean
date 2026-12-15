module

public import Paper.Forms

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Compound

variable {I J K : Type*} [LinearOrder I] [LinearOrder J] [LinearOrder K]
    [Fintype I] [Fintype J] [Fintype K] {p : ℕ}

open scoped MatrixOrder

/-! ## Positive rank-one expansion of mixed exterior powers (§5)

The coefficient of a product of weights is a sum of the corresponding
rank-one Gram matrices. A diagonal operator on the stacked rows keeps
track of the weights, including multiplicities. -/

theorem unit_factor {I : Type*} [Fintype I] [DecidableEq I] {A B : Matrix I I ℝ} (h : A * B = 1) : IsUnit B := by
  have hi : IsUnit (A*B) := h.symm ▸ isUnit_one
  rw [isUnit_iff_isUnit_det,det_mul,IsUnit.mul_iff] at hi
  exact (isUnit_iff_isUnit_det _).mpr hi.2

theorem lift_unit (p : ℕ) {A : Matrix I I ℝ} (h : IsUnit A) : IsUnit (lift p A) := by
  have hi : lift p A⁻¹ * lift p A = 1 := by rw [← mul,unit_left h,one]
  exact unit_factor hi

theorem lift_psd (p : ℕ) {A : Matrix I I ℝ} (h : A.PosSemidef) :
    (lift p A).PosSemidef := by
  obtain ⟨M,hM⟩ := gram h
  rw [hM,mul,transpose]
  simpa only [Matrix.mul_one] using congr_psd PosSemidef.one (lift p M)

theorem lift_pd (p : ℕ) {A : Matrix I I ℝ} (h : A.PosDef) : (lift p A).PosDef := by
  obtain ⟨M,hu,hM⟩ := gram_unit h
  rw [hM,mul,transpose]
  simpa only [Matrix.mul_one] using congr_pd PosDef.one (lift_unit p hu)

def stack (R : J → Matrix I I ℝ) : Matrix (J ×ₗ I) I ℝ :=
  Matrix.of fun z i => R (ofLex z).1 (ofLex z).2 i

def repeatWeight (I : Type*) (a : J → ℝ) (z : J ×ₗ I) := a (ofLex z).1

theorem weighted_gram (R : J → Matrix I I ℝ) (a : J → ℝ) :
    (stack R)ᵀ * diagonal (repeatWeight I a) * stack R = ∑ j, a j • ((R j)ᵀ * R j) := by
  ext i k
  rw [Matrix.mul_apply,Matrix.sum_apply,← toLex.sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_diagonal,transpose_apply,transpose_apply]
  change R j l i * a j * R j l k = _
  ring

/-- Cauchy–Binet expansion over ordered p-subsets of the rank-one factors. -/
theorem expansion (p : ℕ) {D : J → Matrix I I ℝ} (h : ∀ j, (D j).PosSemidef) :
    ∃ M : Matrix (Idx (J ×ₗ I) p) (Idx I p) ℝ, ∀ a : J → ℝ,
      lift p (∑ j, a j • D j) = Mᵀ * diagonal (weights p (repeatWeight I a)) * M := by
  choose R hR using fun j => gram (h j)
  refine ⟨lift p (stack R),fun a => ?_⟩
  simp_rw [hR]
  rw [← weighted_gram,mul,mul,transpose,on_diagonal]

omit [Fintype I] in
theorem weights_mono (p : ℕ) {v w : I → ℝ} (hv : 0 ≤ v) (hw : v ≤ w) :
    weights p v ≤ weights p w := fun _ =>
  Finset.prod_le_prod₀ (fun _ _ => hv _) (fun _ _ => hw _)

theorem expansion_mono (p : ℕ) {D : J → Matrix I I ℝ} (h : ∀ j, (D j).PosSemidef)
    {a b : J → ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    lift p (∑ j, a j • D j) ≤ lift p (∑ j, b j • D j) := by
  obtain ⟨M,hM⟩ := expansion p h
  rw [hM,hM]
  apply congr_mono
  rw [Matrix.le_iff,diagonal_sub]
  apply PosSemidef.diagonal
  exact fun _ => sub_nonneg.mpr (weights_mono p
    (v := repeatWeight I a) (w := repeatWeight I b) (fun _ => ha _) (fun _ => hab _) _)

theorem lift_mono (p : ℕ) {A B : Matrix I I ℝ} (ha : A.PosSemidef) (hab : A ≤ B) :
    lift p A ≤ lift p B := by
  let D : Fin 2 → Matrix I I ℝ := ![A,B-A]
  have hD : ∀ j, (D j).PosSemidef := by
    intro j
    fin_cases j
    · exact ha
    · exact Matrix.le_iff.mp hab
  let a : Fin 2 → ℝ := ![1,0]
  have h₁ : 0 ≤ a := by intro j; fin_cases j <;> norm_num [a]
  have h₂ : a ≤ 1 := by intro j; fin_cases j <;> norm_num [a]
  simpa [Fin.sum_univ_two,a,D] using expansion_mono p hD h₁ h₂

end Compound
end Paper
end
