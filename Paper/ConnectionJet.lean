module

public import Paper.ConnectionDivergence

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Bochner
open Compound
variable {I J : Type*} [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]
    {p : ℕ} {i j k : I} {A B C R : Matrix I I ℝ}

namespace Jet
variable (P : Jet I)

/-! ## Differentiation of exterior multiplication and contraction -/

def alt (a : I → Total I) := ∑ i : I, eps i (a i)
def traceForm (a : I → Total I) := ∑ i : I, insertOp (P.B i) (a i)

def gradAlt (a : I → Total I) (b : I → I → Total I) (i : I) :=
  alt (b i) + ∑ j : I, (eps j * slot (P.Γ i) - slot (P.Γ i) * eps j : Op I) (a j)

def gradTrace (a : I → Total I) (b : I → I → Total I) (i : I) :=
  P.traceForm (b i) + ∑ j : I, insertOp (P.db i j + P.Γ i *ᵥ P.B j) (a j)

def laplace (a : I → Total I) (b : I → I → Total I) :=
  (∑ i : I, ∑ j : I, P.B i j • b i j) + ∑ j : I, P.correction j (a j)

theorem first_order (a : I → Total I) (b : I → I → Total I) :
    P.traceForm (P.gradAlt a b) + alt (P.gradTrace a b) =
      (∑ i : I, ∑ j : I, ((insertOp (P.B i) * eps j : Op I) (b i j) +
        (eps i * insertOp (P.B j) : Op I) (b i j))) + ∑ j : I, P.correction j (a j) := by
  simp only [traceForm,alt,gradTrace,gradAlt,map_add,map_sum,Finset.sum_add_distrib]
  rw [add_add_add_comm]
  congr 1
  simp_rw [← P.commutator_sum,_root_.sum_apply,_root_.add_apply,mul_apply_eq_comp]
  conv_rhs => rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib,map_add,_root_.add_apply]

theorem second_order (b : I → I → Total I) :
    (∑ i : I, ∑ j : I, ((insertOp (P.B i) * eps j : Op I) (b i j) +
        (eps i * insertOp (P.B j) : Op I) (b i j))) =
    (∑ i : I, ∑ j : I, P.B i j • b i j) -
      ∑ k : I, ∑ i : I, (eps k * insertOp (P.B i) : Op I) (b i k - b k i) := by
  simp only [map_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have he (i j : I) : (insertOp (P.B i) * eps j : Op I) (b i j) =
      P.B i j • b i j - (eps j * insertOp (P.B i) : Op I) (b i j) := by
    rw [eq_sub_iff_add_eq,← _root_.add_apply,insert_eps,_root_.smul_apply]
    rfl
  simp only [he,Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f:=fun (i j : I) => (eps j * insertOp (P.B i) : Op I) (b i j))]
  abel

theorem weitzenbock {a : Total I} (ha : Grade p a)
    (u : I → Total I) (b : I → I → Total I)
    (hc : ∀ i j, b i j - b j i = curvature P.A i j a) :
    P.laplace u b = P.traceForm (P.gradAlt u b) + alt (P.gradTrace u b) +
      (p:ℝ) • energyRate P.B P.A a := by
  rw [P.first_order,P.second_order,laplace,← curvature_contraction ha P.speed P.symm]
  simp only [hc,_root_.sum_apply,mul_apply_eq_comp]
  abel

end Jet

end Bochner
end Paper
end
