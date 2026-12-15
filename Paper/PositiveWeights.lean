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

/-! ## Nonnegative polynomial coefficients on the rays used for transport -/

open Compound SectionData

theorem positive_sum {ι : Type*} (f : ι → ℝ → ℝ) (s : Finset ι)
    (h : ∀ i, PositiveRay (f i)) : PositiveRay (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨P,hP,hp⟩ := h i
    obtain ⟨Q,hQ,hq⟩ := ih
    refine ⟨P+Q,fun n => ?_,fun t ht => ?_⟩
    · rw [Polynomial.coeff_add]
      exact add_nonneg (hP n) (hQ n)
    · simp only [Polynomial.eval_add,Finset.sum_insert hi,hp t ht,← hq t ht]

theorem positive_affine {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    PositiveRay (fun t => u+t*v) := by
  refine ⟨Polynomial.C u + Polynomial.X * Polynomial.C v,fun n => ?_,fun _ _ => by simp; ring⟩
  rw [Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_mul_C,Polynomial.coeff_X]
  split_ifs <;> positivity

theorem positive_value {C : Exponent J q → ℝ} (hC : ∀ r, 0 ≤ C r) {x y : J → ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    PositiveRay (fun t => value C (x+t • y)) := by
  apply positive_sum (fun r t => term r (x+t • y) • C r)
  intro r
  obtain ⟨w,rfl⟩ := ofWord_surjective r
  simp only [word_value,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have hc : PositiveRay (fun _ => C (ofWord w)) := by
    simpa using positive_affine (hC (ofWord w)) (le_rfl : (0:ℝ) ≤ 0)
  exact (PositiveRay.product (f:=fun i t => x (w i) + t*y (w i)) Finset.univ
    (fun _ => positive_affine (hx _) (hy _))).mul hc

theorem positive_test [Fintype K] {C : Exponent J q → Matrix K K ℝ}
    (hC : ∀ r, (C r).PosSemidef) (ω : K → ℝ) {x y : J → ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    PositiveRay (fun t => Compound.eval (value C (x+t • y)) ω) := by
  simp_rw [test_value]
  exact positive_value (fun r => eval_nonneg (hC r) ω) hx hy

end Homogeneous
end Paper
end
