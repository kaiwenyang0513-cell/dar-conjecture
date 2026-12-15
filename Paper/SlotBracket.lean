module

public import Paper.SlotCommutators
public import Paper.GradedForms

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Bochner
open Compound
variable {I J : Type*} [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]
    {p : ℕ} {i j k : I} {A B C R : Matrix I I ℝ}

/-! ## The action of a connection on covariant slots -/

theorem bracket_mul (U V T : Op I) :
    bracket T (U * V) = U * bracket T V + bracket T U * V := by
  change U * V * T - T * (U * V) = U * (V*T-T*V) + (U*T-T*U)*V
  rw [mul_sub,sub_mul,mul_assoc U V T,mul_assoc U T V,mul_assoc T U V]
  abel

theorem op_neg_mul (X Y : Op I) : -X * Y = -(X*Y) := by
  ext a s
  rfl

theorem bracket_wedge (A : Matrix I I ℝ) (v : I → ℝ) :
    bracket (slot A) (wedge v) = -wedge (v ᵥ* A) := by
  have he (i) : bracket (slot A) (eps i) = -wedge (A i) := by
    rw [← comm_eps]
    exact (neg_sub _ _).symm
  have hv : v ᵥ* A = ∑ i, v i • A i := by
    ext i
    simp [Finset.sum_apply,vecMul,dotProduct]
  rw [wedge_eq v,map_sum,hv,map_sum]
  simp only [map_smul,he,smul_neg,Finset.sum_neg_distrib]

theorem bracket_iot (A : Matrix I I ℝ) (i : I) :
    bracket (slot A) (iot i) = insertOp (Aᵀ i) := by
  rw [← neg_inj,← comm_iot]
  exact neg_sub _ _

theorem comm_slots (A B : Matrix I I ℝ) :
    slot A * slot B - slot B * slot A = slot (B * A) - slot (A * B) := by
  change bracket (slot B) (slot A) = _
  rw [slot_by_row A,map_sum]
  simp only [bracket_mul,bracket_iot,bracket_wedge,op_neg_mul,← sub_eq_add_neg,Finset.sum_sub_distrib]
  congr 1
  · simp only [wedge_eq,Finset.sum_mul,smul_mul_assoc]
    rw [Finset.sum_comm,slot_by_column]
    apply Finset.sum_congr rfl
    intro i _
    have hv : (B*A)ᵀ i = ∑ j, A j i • Bᵀ j := by
      ext j
      simp [Finset.sum_apply,Matrix.mul_apply,mul_comm]
    rw [hv,map_sum,Finset.mul_sum]
    simp only [map_smul,mul_smul_comm]
  rw [slot_by_row]
  rfl

theorem sandwich (T : Op I) :
    ∑ i, eps i * T * iot i = T * slot (1 : Matrix I I ℝ) + ∑ i, bracket T (eps i) * iot i := by
  rw [number,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change eps i * T * iot i = T * (eps i * iot i) + (eps i*T-T*eps i)*iot i
  rw [sub_mul,← mul_assoc,add_comm,sub_add_cancel]

theorem slot_sandwich (A : Matrix I I ℝ) :
    ∑ i, eps i * slot A * iot i = slot A * slot (1:Matrix I I ℝ) - slot A := by
  have h (i) : bracket (slot A) (eps i) = -wedge (A i) := by
    rw [← comm_eps]
    exact (neg_sub _ _).symm
  rw [sandwich]
  simp only [h,op_neg_mul,Finset.sum_neg_distrib,← slot_by_row,sub_eq_add_neg]

end Bochner
end Paper
end
