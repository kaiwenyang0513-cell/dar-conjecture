module

public import Paper.FluxSquares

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

/-! ## The interior and Neumann boundary identities of Section 7 -/

variable {a : Total I} {u : I → Total I} {b : I → I → Total I}

theorem bochner (ha : Grade p a) (hc : ∀ i j, b i j - b j i = curvature P.A i j a)
    (h₁ : P.gradAlt u b = 0) :
    P.divPair 0 a u (P.raise u) (P.nablaRaise u b) =
      gradNorm P.B u + (p:ℝ)*metric P.B (energyRate P.B P.A a) a +
        metric P.B (alt (P.gradTrace u b)) a := by
  rw [P.div_raise,P.weitzenbock ha u b hc,h₁]
  simp only [traceForm,Pi.zero_apply,map_zero,Finset.sum_const_zero,mulVec_zero,zero_smul,
    zero_add,add_zero,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem flux (v : I → ℝ) (a : Total I) (u : I → Total I) :
    P.cross a u v = metric P.B (∑ i, (P.B *ᵥ v) i • u i) a := by
  rw [← P.sum_raise]
  simp only [cross,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]

theorem neumann (ha : Grade p a) (h₀ : alt u = 0) (v : I → ℝ) (C : Matrix I I ℝ) (r : ℝ)
    (ht : insertOp (P.B *ᵥ v) a = 0)
    (hn : ∃ z, alt (contractGrad (P.B *ᵥ v) (P.B*C-r • (1:Matrix I I ℝ)) a u) = wedge v z) :
    P.cross a u v = (p:ℝ)*r*metric P.B a a - metric P.B (slot (P.B*C) a) a := by
  obtain ⟨z,hz⟩ := hn
  have he := cartan (P.B *ᵥ v) (P.B*C-r • (1:Matrix I I ℝ)) a u
  rw [hz,h₀,map_zero,add_zero,map_sub,map_smul,_root_.sub_apply,_root_.smul_apply,
    (grade_iff _).mp ha] at he
  have hh := congrArg (fun b => metric P.B b a) he
  simp only [metric_wedge,ht,map_zero,map_add,map_sub,map_smul,LinearMap.add_apply,
    LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at hh
  rw [P.flux]
  linarith

def driftGrad (r : I → ℝ) (J : Matrix I I ℝ) (a : Total I)
    (u : I → Total I) (b : I → I → Total I) :=
  P.gradTrace u b + contractGrad (P.B *ᵥ r) J a u

theorem weighted_bochner (ha : Grade p a) (hc : ∀ i j, b i j - b j i = curvature P.A i j a)
    (h₀ : alt u = 0) (h₁ : P.gradAlt u b = 0) (r : I → ℝ) (J : Matrix I I ℝ) :
    P.divPair r a u (P.raise u) (P.nablaRaise u b) -
      P.divPair r a u (fun i => eps i (P.weightedTrace r a u))
        (P.nablaEps (P.weightedTrace r a u) (P.driftGrad r J a u b)) =
      gradNorm P.B u + (p:ℝ)*metric P.B (energyRate P.B P.A a) a -
        metric P.B (slot J a) a - metric P.B (P.weightedTrace r a u) (P.weightedTrace r a u) := by
  rw [P.div_raise,P.div_eps,P.weighted ha u b hc h₀ h₁,driftGrad]
  simp only [map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    smul_eq_mul]
  ring

end Jet

end Bochner
end Paper
end
