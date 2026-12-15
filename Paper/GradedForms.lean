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

/-! ## The number operator and the homogeneous summands -/
open Nerve

def Grade (p : ℕ) (a : Total I) : Prop := ∀ s, s.card ≠ p → a s = 0

def project (p : ℕ) : Total I →L[ℝ] (Idx I p → ℝ) := LinearMap.toContinuousLinearMap {
  toFun a s := a s.val
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl }

def embed (p : ℕ) : (Idx I p → ℝ) →L[ℝ] Total I := LinearMap.toContinuousLinearMap {
  toFun a s := if h : s.card = p then a ⟨s,h⟩ else 0
  map_add' := by
    intro a b
    ext s
    by_cases h : s.card = p <;> simp [h]
  map_smul' := by
    intro c a
    ext s
    by_cases h : s.card = p <;> simp [h] }

section
omit [LinearOrder I]

theorem embed_apply (a : Idx I p → ℝ) (s : Finset I) :
    embed p a s = if h : s.card = p then a ⟨s,h⟩ else 0 := rfl

theorem project_embed (a : Idx I p → ℝ) : project p (embed p a) = a := by
  ext s
  change embed p a s.val = _
  rw [embed_apply,dite_eq_left (show s.val.card = p from s.property)]

theorem homogeneous (a : Idx I p → ℝ) : Grade p (embed p a) :=
  fun s hs => by rw [embed_apply,dite_eq_right hs]

theorem Grade.recover {a : Total I} (h : Grade p a) : embed p (project p a) = a := by
  ext s
  rw [embed_apply]
  split
  · rfl
  exact (h _ ‹_›).symm

end

theorem number : slot (1 : Matrix I I ℝ) = ∑ i, eps i * iot i := by
  simp [slot_eq,Matrix.one_apply,ite_smul]

theorem number_apply (a : Total I) (s : Finset I) :
    slot (1 : Matrix I I ℝ) a s = (s.card:ℝ) * a s := by
  rw [number,_root_.sum_apply,Finset.sum_apply]
  have he (i : I) : (eps i * iot i) a s = if i ∈ s then a s else 0 := by
    change upAt i (downAt i a) s = _
    by_cases hi : i ∈ s
    · simp [hi,upAt,downAt,sign_erase le_rfl,Finset.insert_erase hi,sign_sq,← mul_assoc]
    simp [hi,upAt]
  simp [he]

theorem grade_iff (a : Total I) :
    Grade p a ↔ slot (1 : Matrix I I ℝ) a = (p:ℝ) • a := by
  constructor
  · intro h
    ext s
    rw [number_apply,Pi.smul_apply,smul_eq_mul]
    by_cases he : s.card = p
    · rw [he]
    rw [h s he,mul_zero,mul_zero]
  intro h s hs
  have hh := congrFun h s
  rw [number_apply,Pi.smul_apply,smul_eq_mul,← sub_eq_zero,← sub_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hs))

end Bochner
end Paper
end
