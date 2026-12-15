module

public import Paper.LogTangents
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace SectionData

open scoped MatrixOrder

open Real Scalar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {U V X : E} {f g : E → ℝ} {q r s a b : ℝ} {m p : ℕ}

/-! ## Keeping orders zero and one in a polynomial with nonnegative coefficients -/

def PositiveRay (f : ℝ → ℝ) : Prop :=
  ∃ P : Polynomial ℝ, (∀ n, 0 ≤ P.coeff n) ∧ ∀ t : ℝ, 0 ≤ t → f t = P.eval t

theorem linear_floor (P : Polynomial ℝ) (h : ∀ n, 0 ≤ P.coeff n) (ha : 0 ≤ a) :
    P.eval 0 + a * (Polynomial.derivative P).eval 0 ≤ P.eval a := by
  rw [← Polynomial.coeff_zero_eq_eval_zero,← Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_derivative,Nat.cast_zero,zero_add,zero_add,mul_one,
    Polynomial.eval_eq_sum_range' (n:=P.natDegree+2) (by omega) a]
  have hle : Finset.range 2 ⊆ Finset.range (P.natDegree+2) := Finset.range_mono (by omega)
  have h₁ := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => P.coeff i*a^i) hle
    (fun i _ _ => mul_nonneg (h i) (pow_nonneg ha i))
  simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,
    mul_one,mul_comm a] using h₁

theorem PositiveRay.floor {g : ℝ → ℝ} (h : PositiveRay g) {v : ℝ} (hd : HasDerivAt g v 0)
    (ha : 0 ≤ a) : g 0 + a*v ≤ g a := by
  obtain ⟨P,hp,he⟩ := h
  have hd' : HasDerivWithinAt (fun t => P.eval t) v (Ici 0) 0 :=
    hd.hasDerivWithinAt.congr (fun t ht => (he t ht).symm) (he 0 le_rfl).symm
  rw [he a ha,he 0 le_rfl,← hd'.derivWithin (uniqueDiffWithinAt_Ici (0:ℝ)),
    (P.hasDerivAt 0).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici (0:ℝ))]
  exact linear_floor P hp ha

theorem PositiveRay.mul {f g : ℝ → ℝ} (hf : PositiveRay f) (hg : PositiveRay g) :
    PositiveRay (fun t => f t*g t) := by
  obtain ⟨P,hp,hf⟩ := hf
  obtain ⟨Q,hq,hg⟩ := hg
  refine ⟨P*Q,fun n => ?_,fun t ht => ?_⟩
  · rw [Polynomial.coeff_mul]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (hp _) (hq _)
  · simp only [Polynomial.eval_mul,hf t ht,hg t ht]

theorem PositiveRay.one : PositiveRay (fun _ => 1) := by
  refine ⟨1,fun n => ?_,by simp⟩
  rw [Polynomial.coeff_one]
  split <;> simp

theorem PositiveRay.affine (ha : 0 ≤ a) :
    PositiveRay (fun t => 1+t*a) := by
  refine ⟨1+Polynomial.X * Polynomial.C a,fun n => ?_,fun t _ => by simp; ring⟩
  rw [Polynomial.coeff_add,Polynomial.coeff_one,Polynomial.coeff_mul_C,
    Polynomial.coeff_X]
  split_ifs <;> positivity

theorem PositiveRay.product {κ : Type*} {f : κ → ℝ → ℝ} (u : Finset κ)
    (h : ∀ i, PositiveRay (f i)) : PositiveRay (fun t => ∏ i ∈ u, f i t) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using PositiveRay.one
  | @insert i u hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (h i).mul ih

end SectionData
end Paper
end
