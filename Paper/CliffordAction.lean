module

public import Paper.SlotBracket

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Bochner
open Compound
variable {I J : Type*} [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]
    {p : ℕ} {i j k : I} {A B C R : Matrix I I ℝ}

/-! ## Contraction in a variable metric -/

theorem insert_eps (v : I → ℝ) (j : I) :
    insertOp v * eps j + eps j * insertOp v = v j • (1 : Op I) := by
  rw [add_comm,insert_eq,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  have h (i) : eps j * (v i • iot i) + (v i • iot i) * eps j =
      if j = i then v i • (1 : Op I) else 0 := by
    rw [mul_smul_comm,smul_mul_assoc,← smul_add,eps_iot,smul_ite,smul_zero]
  simp only [h,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]

theorem insert_wedge (v w : I → ℝ) :
    insertOp v * wedge w + wedge w * insertOp v = (v ⬝ᵥ w) • (1 : Op I) := by
  rw [wedge_eq,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib,dotProduct,Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm,smul_mul_assoc,← smul_add,insert_eps,smul_smul,mul_comm]

theorem symmetric_sandwich (B : Matrix I I ℝ) (hb : Bᵀ = B) (T : I → Op I)
    (h : ∀ i j, T i * T j + T j * T i = 0) :
    ∑ i, ∑ j, B i j • (T i * T j) = 0 := by
  have he (i j) : B i j • (T i * T j) + B j i • (T j * T i) = 0 := by
    rw [show B j i = B i j from Matrix.ext_iff.mpr hb i j,← smul_add,h,smul_zero]
  apply (show ∀ T : Op I, T + T = 0 → T = 0 from fun T h => by
    have hh : (2:ℝ) • T = 0 := by rw [two_smul,h]
    exact (smul_eq_zero.mp hh).resolve_left two_ne_zero)
  conv_lhs => arg 2;rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib,he,Finset.sum_const_zero]

theorem insert_square (hb : Bᵀ = B) :
    ∑ i, insertOp (B i) * iot i = 0 := by
  simp only [insert_eq,Finset.sum_mul,smul_mul_assoc]
  rw [Finset.sum_comm]
  exact symmetric_sandwich Bᵀ (by rw [hb];exact hb) iot iot_iot

theorem wedge_square (hb : Bᵀ = B) :
    ∑ i, eps i * wedge (B i) = 0 := by
  simp only [wedge_eq,Finset.mul_sum,mul_smul_comm]
  exact symmetric_sandwich B hb eps eps_eps

theorem wedge_insert (hb : Bᵀ = B) (A : Matrix I I ℝ) :
    ∑ i, wedge (A i) * insertOp (B i) = slot (B*A) := by
  simp only [wedge_eq,Finset.sum_mul,smul_mul_assoc]
  rw [Finset.sum_comm,slot_by_column]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hv : (B*A)ᵀ i = ∑ j, A j i • B j := by
    ext j
    simp only [Matrix.transpose_apply,Matrix.mul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show B k j = B j k from Matrix.ext_iff.mpr hb j k,mul_comm]
  rw [hv,map_sum,Finset.mul_sum]
  simp only [map_smul,mul_smul_comm]

def energyRate (B A : Matrix I I ℝ) : Op I := (B*A).trace • (1:Op I) - slot (B*A)

theorem trace_insert (hA : Aᵀ = A) (hB : Bᵀ = B) :
    ∑ i, insertOp (B i) * wedge (A i) = energyRate B A := by
  rw [energyRate,← wedge_insert hB,eq_sub_iff_add_eq,← Finset.sum_add_distrib,Matrix.trace,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [insert_wedge,Matrix.diag_apply,Matrix.mul_apply,dotProduct]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by
    rw [show A j i = A i j from Matrix.ext_iff.mpr hA i j]

end Bochner
end Paper
end
