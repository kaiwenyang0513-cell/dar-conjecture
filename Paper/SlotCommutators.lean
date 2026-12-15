module

public import Paper.ExteriorSlots

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Bochner
open Compound
variable {I J : Type*} [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]
    {p : ℕ} {i j k : I} {A B C R : Matrix I I ℝ}

/-! ## The infinitesimal action on forms -/

theorem permute_eps (i j k : I) :
    (eps j * iot i) * eps k - eps k * (eps j * iot i) =
      if k = i then eps j else 0 := by
  calc
    _ = eps j * (eps k * iot i + iot i * eps k) -
        (eps j * eps k + eps k * eps j) * iot i := by noncomm_ring
    _ = _ := by rw [eps_iot,eps_eps];split <;> simp

theorem permute_iot (i j k : I) :
    (eps j * iot i) * iot k - iot k * (eps j * iot i) =
      -(if j = k then iot i else 0) := by
  calc
    _ = eps j * (iot i * iot k + iot k * iot i) -
        (eps j * iot k + iot k * eps j) * iot i := by noncomm_ring
    _ = _ := by rw [eps_iot,iot_iot];split <;> simp

def wedge : (I → ℝ) →L[ℝ] Op I := LinearMap.toContinuousLinearMap {
  toFun v := ∑ i, v i • eps i
  map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intros; simp [mul_smul,Finset.smul_sum] }

def insertOp : (I → ℝ) →L[ℝ] Op I := LinearMap.toContinuousLinearMap {
  toFun v := ∑ i, v i • iot i
  map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intros; simp [mul_smul,Finset.smul_sum] }

theorem wedge_eq (v : I → ℝ) : wedge v = ∑ i, v i • eps i := rfl
theorem insert_eq (v : I → ℝ) : insertOp v = ∑ i, v i • iot i := rfl

def bracket (T : Op I) : Op I →ₗ[ℝ] Op I where
  toFun S := S * T - T * S
  map_add' a b := by rw [add_mul,mul_add]; abel
  map_smul' c a := by rw [smul_mul_assoc,mul_smul_comm,smul_sub,RingHom.id_apply]

theorem comm_eps (A : Matrix I I ℝ) (k : I) :
    slot A * eps k - eps k * slot A = wedge (A k) := by
  change bracket (eps k) (slot A) = _
  simp only [slot_eq,map_sum,map_smul]
  have h (i j) : bracket (eps k) (eps j * iot i) = if k = i then eps j else 0 :=
    permute_eps _ _ _
  rw [Finset.sum_comm]
  simp [h,smul_ite,wedge_eq]

theorem comm_iot (A : Matrix I I ℝ) (k : I) :
    slot A * iot k - iot k * slot A = -insertOp (Aᵀ k) := by
  change bracket (iot k) (slot A) = _
  simp only [slot_eq,map_sum,map_smul]
  have h (i j) : bracket (iot k) (eps j * iot i) = -(if j = k then iot i else 0) :=
    permute_iot _ _ _
  simp [h,smul_ite,insert_eq,Finset.sum_neg_distrib]

theorem comm_insert (A : Matrix I I ℝ) (v : I → ℝ) :
    slot A * insertOp v - insertOp v * slot A = -insertOp (A *ᵥ v) := by
  have hi (k : I) : bracket (slot A) (iot k) = insertOp (Aᵀ k) := by
    rw [← neg_inj,← comm_iot]
    exact neg_sub _ _
  have hv : ∑ i, v i • Aᵀ i = A *ᵥ v := by
    ext i
    simp [Finset.sum_apply,mulVec,dotProduct,mul_comm]
  rw [← neg_sub]
  change -bracket (slot A) (insertOp v) = _
  rw [insert_eq v,map_sum]
  rw [← hv,map_sum]
  simp only [map_smul,hi]

theorem slot_by_row (A : Matrix I I ℝ) :
    slot A = ∑ i, wedge (A i) * iot i := by
  simp only [slot_eq,wedge_eq,Finset.sum_mul,smul_mul_assoc]

theorem slot_by_column (A : Matrix I I ℝ) :
    slot A = ∑ i, eps i * insertOp (Aᵀ i) := by
  simp only [slot_eq,insert_eq,Finset.mul_sum,mul_smul_comm,Matrix.transpose_apply]
  rw [Finset.sum_comm]

end Bochner
end Paper
end
