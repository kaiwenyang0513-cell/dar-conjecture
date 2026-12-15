module

public import Paper.DensityWords
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Homogeneous

variable {J : Type*} [Fintype J] [DecidableEq J] {q : ℕ}
    {M : Type*} [AddCommGroup M] [Module ℝ M]

/-! ## Coefficients indexed by exponents of a fixed total degree -/

def count (w : Fin q → J) : J →₀ ℕ := ∑ i, Finsupp.single (w i) 1

def indices (J : Type*) [Fintype J] [DecidableEq J] (q : ℕ) : Finset (J →₀ ℕ) :=
  Finset.univ.image (count (q:=q))

abbrev Exponent (J : Type*) [Fintype J] [DecidableEq J] (q : ℕ) := ↥(indices J q)

def ofWord (w : Fin q → J) : Exponent J q := ⟨count w,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

theorem ofWord_surjective : Function.Surjective (ofWord (J:=J) (q:=q)) := by
  rintro ⟨u,hu⟩
  obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hu
  exact ⟨w,rfl⟩

def term (r : Exponent J q) (a : J → ℝ) : ℝ := r.val.prod fun j e => a j ^ e

theorem word_value (w : Fin q → J) (a : J → ℝ) : term (ofWord w) a = ∏ i, a (w i) := by
  change (∑ i, Finsupp.single (w i) 1).prod (fun j e => a j ^ e) = _
  rw [← Finsupp.prod_finsetSum_index (fun _ => pow_zero _) (fun _ => pow_add _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finsupp.prod_single_index (h:=fun j (n:ℕ) => a j ^ n) (pow_zero _),pow_one]

theorem term_one (r : Exponent J q) : term r 1 = 1 := by
  obtain ⟨w,rfl⟩ := ofWord_surjective r
  simp [word_value]

theorem term_nonneg (r : Exponent J q) {a : J → ℝ} (ha : 0 ≤ a) : 0 ≤ term r a := by
  obtain ⟨w,rfl⟩ := ofWord_surjective r
  rw [word_value]
  exact Finset.prod_nonneg fun _ _ => ha _

theorem term_scale (r : Exponent J q) (a : J → ℝ) (c : ℝ) :
    term r (c • a) = c^q * term r a := by
  obtain ⟨w,rfl⟩ := ofWord_surjective r
  simp [word_value,Finset.prod_mul_distrib]

def value (C : Exponent J q → M) (a : J → ℝ) := ∑ r, term r a • C r

theorem collect {κ : Type*} [Fintype κ] (w : κ → Fin q → J) (B : κ → M) (a : J → ℝ) :
    (∑ i, (∏ k, a (w i k)) • B i) =
      value (fun r => ∑ i with ofWord (w i) = r, B i) a := by
  rw [← Finset.sum_fiberwise Finset.univ (fun i => ofWord (w i)),value]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← (Finset.mem_filter.mp hi).2,word_value]

theorem value_scale (C : Exponent J q → M) (a : J → ℝ) (c : ℝ) :
    value C (c • a) = c^q • value C a := by
  simp only [value,term_scale,mul_smul,Finset.smul_sum]

theorem value_one (C : Exponent J q → M) : value C 1 = ∑ r, C r := by
  simp only [value,term_one,one_smul]

end Homogeneous
end Paper
end
