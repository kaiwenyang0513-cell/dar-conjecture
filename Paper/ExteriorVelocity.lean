module

public import Paper.PullContraction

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

/-! ## An infinitesimal pullback, for rectangular as well as square matrices -/

omit [Fintype J] in
theorem rep_empty (M : Matrix I J ℝ) (a : Total I) : rep M a ∅ = a ∅ := by
  let t : Idx I 0 := ⟨∅,rfl⟩
  have hu (s : Idx I 0) : s = t := Subtype.ext (Finset.card_eq_zero.mp s.property)
  change ((lift 0 M)ᵀ *ᵥ project 0 a) ⟨∅,rfl⟩ = _
  rw [mulVec,dotProduct,Finset.sum_eq_single_of_mem t (Finset.mem_univ _)
    (fun i _ h => absurd (hu i) h),Matrix.transpose_apply,Compound.entry,Matrix.det_fin_zero,one_mul]
  rfl

theorem slot_empty (A : Matrix I I ℝ) (a : Total I) : slot A a ∅ = 0 := by
  simp only [slot_eq,_root_.sum_apply,Finset.sum_apply,_root_.smul_apply,mul_apply_eq_comp]
  have h (i : I) (b : Total I) : eps i b ∅ = 0 := rfl
  simp [h]

theorem front {s : Finset I} (hi : i ∉ s) (a : Total I) :
    a (insert i s) = Nerve.sign i s * iot i a s := by
  change _ = _ * Nerve.downAt i a s
  rw [Nerve.downAt,ite_eq_right hi,smul_eq_mul,← mul_assoc,Nerve.sign_sq,one_mul]

def velocity (A : Matrix I I ℝ) (B : Matrix J J ℝ) (M : Matrix I J ℝ) (a : Total I) :=
  slot B (rep M a) + rep M (slot A a)

theorem move_insert (A : Matrix I I ℝ) (v : I → ℝ) (a : Total I) :
    insertOp v (slot A a) = slot A (insertOp v a) + insertOp (A *ᵥ v) a := by
  have he := comm_insert A v
  rw [← neg_inj,neg_sub,neg_neg,sub_eq_iff_eq_add'] at he
  exact congrArg (fun T : Op I => T a) he

theorem move_iot (A : Matrix I I ℝ) (i : I) (a : Total I) :
    iot i (slot A a) = slot A (iot i a) + insertOp (Aᵀ i) a := by
  rw [← insert_single,move_insert,mulVec_single_one]
  rfl

theorem velocity_iot (A : Matrix I I ℝ) (B : Matrix J J ℝ) (M : Matrix I J ℝ)
    (a : Total I) (i : J) :
    iot i (velocity A B M a) =
      velocity A B M (insertOp (Mᵀ i) a) + rep M (insertOp ((A*M+M*B)ᵀ i) a) := by
  have hh : (A*M+M*B)ᵀ i = A *ᵥ Mᵀ i + M *ᵥ Bᵀ i := by
    ext j
    rfl
  rw [velocity,map_add,move_iot,rep_iot,rep_iot,rep_insert,move_insert,hh,map_add,
    map_add,_root_.add_apply,map_add,velocity]
  abel

theorem velocity_sum (A : Matrix I I ℝ) (B : Matrix J J ℝ) (M : Matrix I J ℝ)
    (a : Total I) (i : J) :
    iot i (velocity A B M a) =
      ∑ k, (M k i • velocity A B M (iot k a) + (A*M+M*B) k i • rep M (iot k a)) := by
  rw [velocity_iot]
  simp only [velocity,insert_eq,_root_.sum_apply,_root_.smul_apply,map_sum,map_smul,
    Matrix.transpose_apply,smul_add,Finset.sum_add_distrib]

end Bochner
end Paper
end
