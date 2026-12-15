module

public import Paper.ConnectionJet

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

/-! ## Cartan formula and the weighted version of the interior identity -/

def contractGrad (V : I → ℝ) (J : Matrix I I ℝ) (a : Total I) (u : I → Total I) (i : I) :=
  insertOp V (u i) + insertOp (Jᵀ i) a

theorem cartan (V : I → ℝ) (J : Matrix I I ℝ) (a : Total I) (u : I → Total I) :
    alt (contractGrad V J a u) + insertOp V (alt u) =
      (∑ i, V i • u i) + slot J a := by
  have he (i) : eps i (insertOp V (u i)) + insertOp V (eps i (u i)) = V i • u i := by
    rw [add_comm]
    exact congrArg (fun U : Op I => U (u i)) (insert_eps V i)
  simp only [alt,contractGrad,map_add,map_sum,Finset.sum_add_distrib,slot_by_column,
    _root_.sum_apply,mul_apply_eq_comp]
  rw [add_right_comm,← Finset.sum_add_distrib]
  simp only [he]

theorem weighted {a : Total I} (ha : Grade p a) (u : I → Total I) (b : I → I → Total I)
    (hc : ∀ i j, b i j - b j i = curvature P.A i j a)
    (h₀ : alt u = 0) (h₁ : P.gradAlt u b = 0) (V : I → ℝ) (J : Matrix I I ℝ) :
    P.laplace u b + ∑ i, V i • u i =
      alt (P.gradTrace u b + contractGrad V J a u) +
        (p:ℝ) • energyRate P.B P.A a - slot J a := by
  have hh := cartan V J a u
  rw [h₀,map_zero,add_zero] at hh
  have hz : P.traceForm 0 = 0 := by simp [traceForm]
  have ha' (s t : I → Total I) : alt (s+t) = alt s + alt t := by
    simp only [alt,Pi.add_apply,map_add,Finset.sum_add_distrib]
  rw [P.weitzenbock ha u b hc,h₁,hz,zero_add,ha',hh]
  abel

theorem contractions (V : I → ℝ) (u : I → Total I) :
    alt (fun i => insertOp V (u i)) + insertOp V (alt u) =
      ∑ i, V i • u i := by
  have he : contractGrad V 0 0 u = fun i => insertOp V (u i) := by
    funext i
    rw [contractGrad,map_zero,add_zero]
  have hh := cartan V 0 0 u
  rwa [he,map_zero,add_zero] at hh

end Jet

end Bochner
end Paper
end
