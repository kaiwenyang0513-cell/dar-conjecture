module

public import Paper.Homogeneous

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Homogeneous

variable {J : Type*} [Fintype J] [DecidableEq J] {q : ℕ}
    {M : Type*} [AddCommGroup M] [Module ℝ M]

/-! ## Interpolation on a finite set of strictly positive nodes

The nodes can depend on the exponent, but not on the polynomial
or on the vector space containing the coefficients. -/

abbrev Positive (J : Type*) := {a : J → ℝ // ∀ j, 0 < a j}

def row (q : ℕ) (a : Positive J) : Exponent J q → ℝ := fun r => term r a

theorem independent_terms (u : Exponent J q → ℝ)
    (h : ∀ a : Positive J, ∑ r, row q a r * u r = 0) : u = 0 := by
  let P := ∑ r, MvPolynomial.monomial (r : Exponent J q).val (u r)
  have hp : P = 0 := by
    apply MvPolynomial.funext_set (fun _ => Ioi (0:ℝ)) (fun _ => Set.Ioi_infinite _)
    intro a ha
    let b : Positive J := ⟨a,fun j => ha j (mem_univ _)⟩
    rw [map_zero,← h b]
    simp only [P,map_sum,MvPolynomial.eval_monomial]
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  ext r
  have hc := congrArg (fun P : MvPolynomial J ℝ => P.coeff r.val) hp
  simp only [P,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,Subtype.val_inj,
    Finset.sum_ite_eq', Finset.mem_univ,↓reduceIte,AddMonoidAlgebra.coeff_zero] at hc
  exact hc

theorem span_rows (q : ℕ) : Submodule.span ℝ (range (row (J:=J) q)) = ⊤ := by
  by_contra hn
  obtain ⟨f,hf,hk⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hn)
  let b := Pi.basisFun ℝ (Exponent J q)
  have hz : (fun r => f (b r)) = 0 := by
    apply independent_terms
    intro a
    have he : f (row q a) = 0 :=
      hk (Submodule.subset_span (mem_range_self _))
    rw [← b.sum_repr (row q a),map_sum] at he
    simpa only [map_smul,smul_eq_mul,b,Pi.basisFun_repr] using he
  apply hf
  exact b.ext fun r => congrFun hz r

theorem nodes (r : Exponent J q) :
    ∃ c : Positive J →₀ ℝ, ∀ s : Exponent J q,
      ∑ a ∈ c.support, c a * term s a.val = if s = r then 1 else 0 := by
  have hb : Pi.single r (1:ℝ) ∈ Submodule.span ℝ (range (row (J:=J) q)) := by
    rw [span_rows]
    exact Submodule.mem_top
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hb
  refine ⟨c,fun s => ?_⟩
  simpa only [Finsupp.sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,row,
    Pi.single_apply] using congrFun hc s

theorem interpolate (r : Exponent J q) :
    ∃ c : Positive J →₀ ℝ, ∀ C : Exponent J q → M,
      ∑ a ∈ c.support, c a • value C a.val = C r := by
  obtain ⟨c,hc⟩ := nodes r
  refine ⟨c,fun C => ?_⟩
  simp only [value,Finset.smul_sum,← mul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul,hc]
  simp

end Homogeneous
end Paper
end
