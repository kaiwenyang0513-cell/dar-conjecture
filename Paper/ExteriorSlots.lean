module

public import Paper.IncidencePair
public import Paper.Compound

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Bochner
open Compound
variable {I J : Type*} [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]
    {p : ℕ} {i j k : I} {A B C R : Matrix I I ℝ}

/-! ## Exterior multiplication and contraction in an ordered basis -/

open Nerve
abbrev Total (I : Type*) := Finset I → ℝ
abbrev Op (I : Type*) [Fintype I] [LinearOrder I] := Total I →L[ℝ] Total I

def eps (i : I) : Op I := LinearMap.toContinuousLinearMap {
  toFun := upAt i
  map_add' := by
    intro a b
    ext s
    by_cases hi : i ∈ s <;> simp [upAt,hi,mul_add]
  map_smul' := by
    intro a b
    ext s
    by_cases hi : i ∈ s <;> simp [upAt,hi,mul_left_comm] }

def iot (i : I) : Op I := LinearMap.toContinuousLinearMap {
  toFun := downAt i
  map_add' := by
    intro a b
    ext s
    by_cases hi : i ∈ s <;> simp [downAt,hi,mul_add]
  map_smul' := by
    intro a b
    ext s
    by_cases hi : i ∈ s <;> simp [downAt,hi,mul_left_comm] }

theorem eps_eps (i j : I) : eps i * eps j + eps j * eps i = 0 := by
  ext a s
  exact anti i j a s

theorem iot_iot (i j : I) : iot i * iot j + iot j * iot i = 0 := by
  ext a s
  exact lower_anti i j a s

theorem eps_iot (i j : I) :
    eps i * iot j + iot j * eps i = if i = j then 1 else 0 := by
  ext a s
  by_cases h : i = j
  · rw [ite_eq_left h]; exact (mixed i j a s).trans (ite_eq_left h)
  rw [ite_eq_right h]; exact (mixed i j a s).trans (ite_eq_right h)

theorem eps_dot (i : I) (a b : Total I) : (eps i a) ⬝ᵥ b = a ⬝ᵥ (iot i b) := by
  let e := (switch_twice i).toPerm
  rw [dotProduct,dotProduct,← Equiv.sum_comp e (fun s => a s * iot i b s)]
  apply Finset.sum_congr rfl
  intro s _
  change upAt i a s * b s = a (switch i s) * downAt i b (switch i s)
  by_cases hi : i ∈ s <;> simp [upAt,downAt,switch,hi,sign_erase le_rfl,mul_assoc,mul_left_comm]

def slot : Matrix I I ℝ →L[ℝ] Op I := LinearMap.toContinuousLinearMap {
  toFun A := ∑ i, ∑ j, A i j • (eps j * iot i)
  map_add' := by
    intro A B
    simp only [Matrix.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' := by
    intro c A
    simp only [Matrix.smul_apply,smul_eq_mul,mul_smul,RingHom.id_apply,Finset.smul_sum] }

theorem slot_eq (A : Matrix I I ℝ) : slot A = ∑ i, ∑ j, A i j • (eps j * iot i) := rfl

theorem slot_dot (A : Matrix I I ℝ) (a b : Total I) :
    (slot A a) ⬝ᵥ b = a ⬝ᵥ (slot Aᵀ b) := by
  simp only [slot_eq,_root_.sum_apply,_root_.smul_apply,mul_apply_eq_comp ,
    sum_dotProduct,dotProduct_sum,smul_dotProduct,dotProduct_smul,Matrix.transpose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [eps_dot,dotProduct_comm a,eps_dot,dotProduct_comm (iot i b)]

end Bochner
end Paper
end
