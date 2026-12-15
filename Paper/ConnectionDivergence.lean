module

public import Paper.SymmetricConnection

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

/-! ## Divergence cancellations in arbitrary coordinates -/

theorem density_trace (j : I) :
    ∑ i, (P.db i i j + P.B i j * P.density i) = -∑ i, P.B i ⬝ᵥ P.Γ i j := by
  have hp (i : I) : P.db i i j =
      -(∑ k, P.dual i i k * P.B k j) - P.B i ⬝ᵥ P.Γ i j := by
    simp only [db,Matrix.neg_apply,Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,
      dotProduct,neg_add,sub_eq_add_neg]
  have ht : (∑ i, ∑ k, P.dual i i k * P.B k j) = ∑ i, P.B i j * P.density i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [density,Matrix.trace,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [P.dual_free k k i,Matrix.diag_apply,mul_comm]
  simp only [hp,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib,ht]
  ring

theorem delta_slot (j : I) :
    ∑ i, eps i * insertOp (P.B *ᵥ P.Δ i j) =
      ∑ i, P.B i j • slot (P.Δ i) := by
  simp only [P.row_delta,map_sum,map_smul,Finset.mul_sum,mul_smul_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.smul_sum,← slot_by_column,show P.B j i = P.B i j from Matrix.ext_iff.mpr P.symm i j]

theorem torsion_swap (j : I) :
    ∑ i, wedge (P.Γ i j) * insertOp (P.B i) =
      ∑ i, eps i * insertOp (P.B *ᵥ P.Γ i j) := by
  simp only [wedge_eq,Finset.sum_mul,smul_mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hv : P.B *ᵥ P.Γ i j = ∑ k, P.Γ k j i • P.B k := by
    ext l
    simp only [mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => by
      rw [P.conn i j k,show P.B l k = P.B k l from Matrix.ext_iff.mpr P.symm k l,mul_comm]
  rw [hv,map_sum,Finset.mul_sum]
  simp only [map_smul,mul_smul_comm]

def correction (j : I) : Op I := ∑ i, (P.db i i j • (1:Op I) + P.B i j • P.action i)

theorem correction_eq (j : I) :
    P.correction j = (-∑ i, P.B i ⬝ᵥ P.Γ i j) • (1:Op I) -
      ∑ i, P.B i j • slot (P.Δ i) := by
  have h (i : I) : P.db i i j • (1:Op I) + P.B i j • P.action i =
      (P.db i i j + P.B i j * P.density i) • (1:Op I) - P.B i j • slot (P.Δ i) := by
    rw [action,smul_sub,smul_smul,add_smul,add_sub_assoc]
  simp only [correction,h,Finset.sum_sub_distrib,← Finset.sum_smul,P.density_trace]

theorem op_mul_neg (X Y : Op I) : X * -Y = -(X*Y) := by
  ext a s
  change X (-(Y a)) s = (-X (Y a)) s
  rw [map_neg]

theorem op_neg_smul (a : ℝ) (X : Op I) : (-a) • X = -(a • X) := by
  ext f s
  change (-a) * X f s = -(a * X f s)
  rw [neg_mul]

theorem commutator_sum (j : I) :
    ∑ i, (insertOp (P.B i) * (eps j * slot (P.Γ i) - slot (P.Γ i) * eps j) +
        eps i * insertOp (P.db i j + P.Γ i *ᵥ P.B j)) = P.correction j := by
  have he (i : I) : insertOp (P.B i) * (eps j * slot (P.Γ i) - slot (P.Γ i) * eps j) =
      wedge (P.Γ i j) * insertOp (P.B i) - (P.B i ⬝ᵥ P.Γ i j) • (1:Op I) := by
    rw [← neg_sub,comm_eps,← insert_wedge,op_mul_neg]
    abel
  have hf (i : I) : insertOp (P.db i j + P.Γ i *ᵥ P.B j) =
      -(insertOp (P.B *ᵥ P.Γ i j) + insertOp (P.B *ᵥ P.Δ i j)) := by
    rw [P.row_db,dual,show (P.Γ i + P.Δ i) j = P.Γ i j + P.Δ i j by rfl,
      Matrix.mulVec_add,map_neg,map_add]
  simp only [he,hf,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_smul,
    op_mul_neg,mul_add,Finset.sum_neg_distrib,P.torsion_swap,P.delta_slot,P.correction_eq,op_neg_smul]
  abel

end Jet

end Bochner
end Paper
end
