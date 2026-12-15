module

public import Paper.MatrixValues

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Homogeneous

variable {J : Type*} [Fintype J] [DecidableEq J] {q : ℕ}
    {K : Type*}
open scoped MatrixOrder

/-! ## Signed coordinates and comparison of constant terms -/

open Polynomial

theorem line (C : Exponent J q → ℝ) (x y : J → ℝ) :
    ∃ P : Polynomial ℝ, ∀ t : ℝ, P.eval t = value C (x + t • y) := by
  have hm (r : Exponent J q) : ∃ P : Polynomial ℝ, ∀ t : ℝ,
      P.eval t = term r (x + t • y) * C r := by
    obtain ⟨w,rfl⟩ := ofWord_surjective r
    refine ⟨(∏ i, (Polynomial.C (x (w i)) + Polynomial.X * Polynomial.C (y (w i)))) *
      Polynomial.C (C (ofWord w)),fun t => ?_⟩
    simp only [eval_mul,eval_prod,eval_add,eval_X,eval_C,word_value,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul]
  choose P hP using hm
  exact ⟨∑ r, P r,fun t => by simp only [eval_finsetSum,hP,value,smul_eq_mul]⟩

theorem constant_term {L : Type*} [Fintype L] [DecidableEq L] {p : ℕ}
    (C : Exponent J q → ℝ) (D : Exponent L p → ℝ) (x y : J → ℝ) (u v : L → ℝ)
    (he : ∀ᶠ t : ℝ in atTop, value C (x+t • y) = value D (u+t • v)) :
    value C x = value D u := by
  obtain ⟨P,hP⟩ := line C x y
  obtain ⟨Q,hQ⟩ := line D u v
  obtain ⟨t₀,ht⟩ := eventually_atTop.1 he
  have hp : P = Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    exact (Set.Ici_infinite t₀).mono fun t h =>
      (hP t).trans ((ht t h).trans (hQ t).symm)
  rw [hp] at hP
  simpa only [zero_smul,add_zero] using (hP 0).symm.trans (hQ 0)

theorem constant_matrix {L : Type*} [Fintype L] [DecidableEq L] {p : ℕ}
    (C : Exponent J q → Matrix K K ℝ) (D : Exponent L p → Matrix K K ℝ)
    (x y : J → ℝ) (u v : L → ℝ)
    (he : ∀ᶠ t : ℝ in atTop, value C (x+t • y) = value D (u+t • v)) :
    value C x = value D u := by
  ext i j
  rw [value_apply,value_apply]
  apply constant_term _ _ _ y _ v
  filter_upwards [he] with t ht
  rw [← value_apply,← value_apply,ht]

end Homogeneous
end Paper
end
