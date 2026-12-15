module

public import Paper.ExteriorMetric

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Bochner
open Compound
variable {I J : Type*} [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]
    {p : ℕ} {i j k : I} {A B C R : Matrix I I ℝ}

open DeRham
open scoped ContDiff
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped MatrixOrder

/-! ## Convexity gives the sign of the boundary term -/

theorem slot_outer (v w : I → ℝ) :
    slot (vecMulVec v w) = wedge w * insertOp v := by
  rw [slot_by_column]
  have h (i) : (vecMulVec v w)ᵀ i = w i • v := by
    ext j
    exact mul_comm _ _
  simp only [h,map_smul,mul_smul_comm,wedge_eq,Finset.sum_mul,smul_mul_assoc]

omit [LinearOrder I] in
theorem outer_gram (M : Matrix I I ℝ) :
    Mᵀ * M = ∑ i, vecMulVec (M i) (M i) := by
  ext i j
  simp [Matrix.sum_apply,Matrix.mul_apply,Matrix.vecMulVec_apply]

theorem positive_slot (hb : B.PosSemidef) (hc : C.PosSemidef) (a : Total I) :
    0 ≤ metric B (slot (B*C) a) a := by
  obtain ⟨M,hm⟩ := gram hc
  rw [hm,outer_gram,Finset.mul_sum]
  simp only [Matrix.mul_vecMulVec,map_sum,slot_outer,_root_.sum_apply,mul_apply_eq_comp,
    LinearMap.sum_apply,metric_wedge]
  exact Finset.sum_nonneg (fun _ _ => metric_nonneg hb _)

def gradNorm (B : Matrix I I ℝ) (u : I → Total I) :=
  ∑ i, ∑ j, B i j * metric B (u i) (u j)

theorem gradNorm_decomp (u : I → Total I) (M : Matrix I I ℝ) (h : B = Mᵀ*M) :
    gradNorm B u = ∑ i, metric B (∑ j, M i j • u j) (∑ j, M i j • u j) := by
  unfold gradNorm
  have hm (i j) : B i j = ∑ k, M k i * M k j := by rw [h];rfl
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,hm,
    Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem gradNorm_nonneg (hb : B.PosSemidef) (u : I → Total I) : 0 ≤ gradNorm B u := by
  obtain ⟨M,hm⟩ := gram hb
  rw [gradNorm_decomp u M hm]
  exact Finset.sum_nonneg (fun _ _ => metric_nonneg hb _)

theorem weighted_slot (hb : B.PosSemidef) (hc : C.PosSemidef) {a : Total I} (ha : Grade p a)
    (v : I → ℝ) {r s t : ℝ} (hs : s ≤ 0) (ht : t ≤ 0) :
    metric B (slot (s • (B*C - r • (1:Matrix I I ℝ)) +
      t • vecMulVec (B *ᵥ v) v) a) a ≤ -(p:ℝ)*s*r*metric B a a := by
  simp only [map_add,map_sub,map_smul,slot_outer,_root_.add_apply,_root_.sub_apply,
    _root_.smul_apply,mul_apply_eq_comp,(grade_iff _).mp ha,LinearMap.add_apply,
    LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,metric_wedge]
  linarith [mul_nonpos_of_nonpos_of_nonneg hs (positive_slot hb hc a),
    mul_nonpos_of_nonpos_of_nonneg ht (metric_nonneg hb (insertOp (B *ᵥ v) a))]

end Bochner
end Paper
end
