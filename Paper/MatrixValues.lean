module

public import Paper.MixedDensity
public import Paper.PositivePolynomial

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Homogeneous

variable {J : Type*} [Fintype J] [DecidableEq J] {q : ℕ}
    {K : Type*}
open scoped MatrixOrder

/-! ## Scalar tests of the matrix coefficients -/

open Compound SectionData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞}

theorem term_smooth {a : E → J → ℝ} (ha : ∀ i, ContDiff ℝ n (fun x => a x i))
    (r : Exponent J q) : ContDiff ℝ n (fun x => term r (a x)) := by
  obtain ⟨w,rfl⟩ := ofWord_surjective r
  simp_rw [word_value]
  suffices ∀ s : Finset (Fin q), ContDiff ℝ n (fun x => ∏ i ∈ s, a x (w i)) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact contDiff_const
  | @insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (ha (w i)).mul ih

theorem smooth {a : E → J → ℝ} (ha : ∀ i, ContDiff ℝ n (fun x => a x i))
    (C : Exponent J q → ℝ) : ContDiff ℝ n (fun x => value C (a x)) := by
  unfold value
  exact ContDiff.sum fun r _ => (term_smooth ha r).smul contDiff_const

def component (i j : K) : Matrix K K ℝ →ₗ[ℝ] ℝ where
  toFun A := A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def test [Fintype K] (x : K → ℝ) : Matrix K K ℝ →ₗ[ℝ] ℝ where
  toFun A := Compound.eval A x
  map_add' A B := by rw [Compound.eval,Matrix.add_mulVec,dotProduct_add]; rfl
  map_smul' c A := by rw [Compound.eval,Matrix.smul_mulVec,dotProduct_smul]; rfl

variable {N : Type*} [AddCommGroup N] [Module ℝ N]

theorem value_map (L : Matrix K K ℝ →ₗ[ℝ] N) (C : Exponent J q → Matrix K K ℝ) (a : J → ℝ) :
    L (value C a) = value (fun r => L (C r)) a := by
  simp only [value,map_sum,map_smul]

theorem value_apply (C : Exponent J q → Matrix K K ℝ) (a : J → ℝ) (i j : K) :
    value C a i j = value (fun r => C r i j) a :=
  value_map (component i j) C a

theorem test_value [Fintype K] (C : Exponent J q → Matrix K K ℝ) (a : J → ℝ) (x : K → ℝ) :
    Compound.eval (value C a) x = value (fun r => Compound.eval (C r) x) a :=
  value_map (test x) C a

end Homogeneous
end Paper
end
