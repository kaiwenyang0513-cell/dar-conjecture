module

public import Paper.MetricFlux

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

/-! ## Compact test functions in the Bochner identity -/

def cross (a : Total I) (u : I → Total I) (w : I → ℝ) :=
  ∑ i, w i * metric P.B (P.raise u i) a

theorem grad_square (a : Total I) (u : I → Total I) (w : I → ℝ) (c : ℝ) :
    gradNorm P.B (fun i => c • u i + w i • a) =
      c^2 * gradNorm P.B u + 2*c*P.cross a u w + eval P.B w * metric P.B a a := by
  let g := fun i j => c * w i * P.B i j * metric P.B (u j) a
  have hh : ∑ i, ∑ j, g i j = c*P.cross a u w := by
    simp only [cross,raise,g,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
      Finset.mul_sum,mul_assoc]
  have hi : ∑ i, ∑ j, g j i = c*P.cross a u w := by rw [Finset.sum_comm];exact hh
  have he (i j) : P.B i j * metric P.B (c • u i + w i • a) (c • u j + w j • a) =
      c^2 * (P.B i j * metric P.B (u i) (u j)) + g i j + g j i +
        w i * (P.B i j * w j) * metric P.B a a := by
    simp only [g,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    rw [metric_symm P.symm a (u j),show P.B j i = P.B i j from Matrix.ext_iff.mpr P.symm i j]
    ring
  rw [gradNorm]
  simp only [he,Finset.sum_add_distrib,hh,hi]
  have hn : ∑ i, ∑ j, c^2 * (P.B i j * metric P.B (u i) (u j)) =
      c^2 * gradNorm P.B u := by simp only [gradNorm,Finset.mul_sum]
  have ha : ∑ i, ∑ j, w i * (P.B i j * w j) * metric P.B a a =
      eval P.B w * metric P.B a a := by simp only [eval,dotProduct,mulVec,Finset.mul_sum,Finset.sum_mul]
  rw [hn,ha]
  ring

theorem cross_bound (hb : P.B.PosSemidef) (a : Total I) (u : I → Total I) (w : I → ℝ)
    (c : ℝ) : -(eval P.B w * metric P.B a a) ≤
      c^2 * gradNorm P.B u + 2*c*P.cross a u w := by
  have hh := gradNorm_nonneg hb (fun i => c • u i + w i • a)
  rw [P.grad_square] at hh
  linarith

theorem eps_bound (hb : P.B.PosSemidef) (a v : Total I) (w : I → ℝ) (c : ℝ) :
    2*c*(∑ i, w i * metric P.B (eps i v) a) ≤
      c^2 * metric P.B v v + eval P.B w * metric P.B a a := by
  have hh : (∑ i, w i * metric P.B (eps i v) a) = metric P.B v (insertOp (P.B *ᵥ w) a) := by
    rw [← metric_wedge,wedge_eq]
    simp only [_root_.sum_apply,_root_.smul_apply,map_sum,LinearMap.sum_apply,map_smul,
      LinearMap.smul_apply,smul_eq_mul]
  rw [hh]
  have ht := metric_nonneg hb (c • v - insertOp (P.B *ᵥ w) a)
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at ht
  rw [metric_symm P.symm (insertOp _ a) v] at ht
  linarith [insertion_bound hb w a]

end Jet

end Bochner
end Paper
end
