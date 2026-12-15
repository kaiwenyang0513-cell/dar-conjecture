module

public import Paper.CliffordAction

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Bochner
open Compound
variable {I J : Type*} [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]
    {p : ℕ} {i j k : I} {A B C R : Matrix I I ℝ}

/-! ## The curvature term in the interior identity of Proposition 7.1 -/

def curvature (A : Matrix I I ℝ) (i k : I) :=
  wedge (A i) * iot k - wedge (A k) * iot i

theorem cross_slot (hb : Bᵀ = B) (v : I → ℝ) :
    ∑ i, insertOp (B i) * wedge v * iot i = insertOp (B *ᵥ v) := by
  have he (i) : insertOp (B i) * wedge v * iot i =
      (B *ᵥ v) i • iot i - wedge v * (insertOp (B i) * iot i) := by
    rw [eq_sub_iff_add_eq,← mul_assoc (wedge v),← add_mul,insert_wedge,smul_mul_assoc,one_mul]
    rfl
  simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum,insert_square hb,mul_zero,sub_zero]
  rfl

theorem single_sum (hA : Aᵀ = A) (hB : Bᵀ = B) (k : I) :
    ∑ i, insertOp (B i) * curvature A i k =
      energyRate B A * iot k - insertOp ((B*A)ᵀ k) := by
  have hv : (B*A)ᵀ k = B *ᵥ (A k) := by
    ext i
    rw [Matrix.transpose_apply,Matrix.mul_apply,mulVec,dotProduct]
    exact Finset.sum_congr rfl fun j _ => by rw [show A j k = A k j from Matrix.ext_iff.mpr hA k j]
  simp only [curvature,mul_sub,← mul_assoc,Finset.sum_sub_distrib]
  rw [cross_slot hB,hv,← Finset.sum_mul,trace_insert hA hB]

theorem sum_curvature (hA : Aᵀ = A) (hB : Bᵀ = B) :
    ∑ k, ∑ i, eps k * insertOp (B i) * curvature A i k =
      energyRate B A * slot (1:Matrix I I ℝ) := by
  have h (k : I) : (∑ i, eps k * insertOp (B i) * curvature A i k) =
      eps k * energyRate B A * iot k - eps k * insertOp ((B*A)ᵀ k) := by
    simp only [mul_assoc,← Finset.mul_sum,single_sum hA hB,mul_sub]
  simp only [h,Finset.sum_sub_distrib,← slot_by_column]
  have hh (k : I) : eps k * energyRate B A * iot k =
      (B*A).trace • (eps k * iot k) - eps k * slot (B*A) * iot k := by
    rw [energyRate,mul_sub,sub_mul,mul_smul_comm,mul_one,smul_mul_assoc]
  simp only [hh,Finset.sum_sub_distrib,← Finset.smul_sum,← number,slot_sandwich]
  rw [energyRate,sub_mul,smul_mul_assoc,one_mul]
  abel

theorem curvature_contraction {a : Total I} (ha : Grade p a) (hA : Aᵀ = A) (hB : Bᵀ = B) :
    (∑ k, ∑ i, eps k * insertOp (B i) * curvature A i k) a =
      (p:ℝ) • energyRate B A a := by
  rw [sum_curvature hA hB,mul_apply_eq_comp,(grade_iff _).mp ha,map_smul]

end Bochner
end Paper
end
