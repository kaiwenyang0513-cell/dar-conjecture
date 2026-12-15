module

public import Paper.PointwiseIdentity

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

/-! ## A local integral estimate with an interior cutoff -/

def currentValue (a : Total I) (u : I → Total I) (v : Total I) (i : I) :=
  metric P.B (P.raise u i) a - metric P.B (eps i v) a

def currentDiv (r : I → ℝ) (a : Total I) (u : I → Total I) (b : I → I → Total I)
    (v : Total I) (q : I → Total I) :=
  P.divPair r a u (P.raise u) (P.nablaRaise u b) -
    P.divPair r a u (fun i => eps i v) (P.nablaEps v q)

def withCut (c : ℝ) (w r : I → ℝ) (a : Total I) (u : I → Total I) (b : I → I → Total I)
    (v : Total I) (q : I → Total I) :=
  c^2 * P.currentDiv r a u b v q + 2*c*(w ⬝ᵥ P.currentValue a u v)

theorem cut_estimate (hb : P.B.PosSemidef)
    {a : Total I} {u : I → Total I} {b : I → I → Total I}
    (ha : Grade p a) (hc : ∀ i j, b i j - b j i = curvature P.A i j a)
    (h₀ : alt u = 0) (h₁ : P.gradAlt u b = 0) (r : I → ℝ)
    {J C : Matrix I I ℝ} (hC : C.PosSemidef) {n : I → ℝ} {s t f : ℝ}
    (hs : s ≤ 0) (ht : t ≤ 0) (hJ : J = s • (P.B*C - f • (1:Matrix I I ℝ)) +
      t • vecMulVec (P.B *ᵥ n) n)
    (c : ℝ) (w : I → ℝ) :
    (p:ℝ)*c^2*(metric P.B (energyRate P.B P.A a) a + s*f*metric P.B a a) ≤
      P.withCut c w r a u b (P.weightedTrace r a u) (P.driftGrad r J a u b) +
        2*c^2*metric P.B (P.weightedTrace r a u) (P.weightedTrace r a u) +
        2*eval P.B w*metric P.B a a := by
  have hslot : metric P.B (slot J a) a ≤ -(p:ℝ)*s*f*metric P.B a a := by
    rw [hJ]
    exact weighted_slot hb hC ha n hs ht
  have he (v : Total I) : w ⬝ᵥ P.currentValue a u v =
      P.cross a u w - ∑ i, w i * metric P.B (eps i v) a := by
    simp only [dotProduct,currentValue,mul_sub,Finset.sum_sub_distrib,cross]
  rw [withCut,currentDiv,P.weighted_bochner ha hc h₀ h₁,he]
  linarith only [mul_le_mul_of_nonneg_left hslot (sq_nonneg c),P.cross_bound hb a u w c,
    P.eps_bound hb a (P.weightedTrace r a u) w c]

end Jet

end Bochner
end Paper
end
