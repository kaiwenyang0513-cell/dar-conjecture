module

public import Paper.MetricDerivative
public import Paper.PositiveSlots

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

/-! ## The two vector fields used for integration by parts -/

def raise (u : I → Total I) (i : I) := ∑ j, P.B i j • u j

def weightedTrace (r : I → ℝ) (a : Total I) (u : I → Total I) :=
  P.traceForm u + insertOp (P.B *ᵥ r) a

def divPair (r : I → ℝ) (a : Total I) (u f g : I → Total I) :=
  ∑ i, (metric P.B (g i + P.action i (f i) + r i • f i) a + metric P.B (f i) (u i))

def nablaRaise (u : I → Total I) (b : I → I → Total I) (i : I) :=
  ∑ j, (P.db i i j • u j + P.B i j • b i j)

theorem sum_raise (v : I → ℝ) (u : I → Total I) :
    ∑ i, v i • P.raise u i = ∑ j, (P.B *ᵥ v) j • u j := by
  simp only [raise,Finset.smul_sum,smul_smul,mulVec,dotProduct,Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [show P.B i j = P.B j i from Matrix.ext_iff.mpr P.symm j i,mul_comm]

theorem sum_covariant (u : I → Total I) (b : I → I → Total I) :
    ∑ i, (P.nablaRaise u b i + P.action i (P.raise u i)) = P.laplace u b := by
  simp only [nablaRaise,raise,map_sum,map_smul,laplace,correction,_root_.sum_apply,
    _root_.add_apply,_root_.smul_apply,Finset.sum_add_distrib,
    show ∀ j, (1:Op I) (u j) = u j from fun _ => rfl]
  rw [Finset.sum_comm (f:=fun i j => P.db i i j • u j),
    Finset.sum_comm (f:=fun i j => P.B i j • (P.action i) (u j))]
  abel

theorem div_raise (r : I → ℝ) (a : Total I) (u : I → Total I) (b : I → I → Total I) :
    P.divPair r a u (P.raise u) (P.nablaRaise u b) =
      metric P.B (P.laplace u b + ∑ j, (P.B *ᵥ r) j • u j) a + gradNorm P.B u := by
  rw [divPair,Finset.sum_add_distrib]
  congr 1
  · rw [← LinearMap.sum_apply,← map_sum,Finset.sum_add_distrib,P.sum_raise,P.sum_covariant]
  simp only [raise,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,gradNorm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [metric_symm P.symm]

def nablaEps (v : Total I) (w : I → Total I) (i : I) :=
  eps i (w i) + eps i (slot (P.Γ i) v) - slot (P.Γ i) (eps i v)

theorem eps_covariant (v : Total I) (w : I → Total I) :
    ∑ i, (P.nablaEps v w i + P.action i (eps i v)) = alt w := by
  have ht := congrArg (fun T : Op I => T v) P.dual_free.adjoint_slot
  have hu := congrArg (fun T : Op I => T v) P.conn.wedge_slot
  simp only [_root_.sum_apply,_root_.sub_apply,dual,map_add,_root_.add_apply,_root_.smul_apply,
    mul_apply_eq_comp,Finset.sum_add_distrib,Finset.sum_sub_distrib] at ht hu
  change _ = (0:Total I) at ht hu
  simp only [nablaEps,action,density,_root_.sub_apply,_root_.smul_apply,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,alt,show ∀ i, (1:Op I) (eps i v) = eps i v from fun _ => rfl]
  rw [hu,add_zero]
  simp only [dual] at *
  rw [sub_eq_zero.mp ht]
  abel

theorem div_eps (r : I → ℝ) (a : Total I) (u : I → Total I) (v : Total I) (w : I → Total I) :
    P.divPair r a u (fun i => eps i v) (P.nablaEps v w) =
      metric P.B (alt w) a + metric P.B v (P.weightedTrace r a u) := by
  have wedge_eq_apply : wedge r v = ∑ i, r i • eps i v := by
    rw [wedge_eq];simp only [_root_.sum_apply,_root_.smul_apply]
  rw [divPair,Finset.sum_add_distrib,← LinearMap.sum_apply,← map_sum,Finset.sum_add_distrib,
    P.eps_covariant,← wedge_eq_apply]
  simp only [map_add,LinearMap.add_apply,metric_wedge,metric_eps P.symm,
    weightedTrace,traceForm,map_sum]
  abel

end Jet

end Bochner
end Paper
end
