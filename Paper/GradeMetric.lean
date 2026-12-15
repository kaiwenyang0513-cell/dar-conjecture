module

public import Paper.ExteriorPull
public import Paper.Forms
public import Paper.LiftOrder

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

/-! ## The exterior metric is the sum of its grade metrics -/
section
omit [LinearOrder I]
theorem expand (a : Total I) :
    ∑ p ∈ Finset.range (Fintype.card I+1), embed p (project p a) = a := by
  ext s
  rw [Finset.sum_apply,Finset.sum_eq_single_of_mem s.card
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ s)))]
  · rw [embed_apply,dite_eq_left rfl]
    rfl
  intro p _ hp
  exact homogeneous _ _ (Ne.symm hp)

theorem dot_embed (v : Idx I p → ℝ) (a : Total I) :
    embed p v ⬝ᵥ a = v ⬝ᵥ project p a := by
  classical
  rw [dotProduct,dotProduct,← Finset.sum_filter_of_ne
    (p:=fun s : Finset I => s.card = p) (by
      intro s _ hs
      by_contra h
      exact hs (by rw [homogeneous v s h,zero_mul]))]
  symm
  apply Finset.sum_bij (fun t _ => t.val)
  · exact fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,t.property⟩
  · exact fun _ _ _ _ he => Subtype.ext he
  · exact fun s hs => ⟨⟨s,(Finset.mem_filter.mp hs).2⟩,Finset.mem_univ _,rfl⟩
  intro t _
  rw [embed_apply,dite_eq_left (show t.val.card = p from t.property)]
  rfl

theorem dot_expand (a b : Total I) :
    a ⬝ᵥ b = ∑ p ∈ Finset.range (Fintype.card I+1), project p a ⬝ᵥ project p b := by
  conv_lhs => rw [← expand a,sum_dotProduct]
  simp_rw [dot_embed]
end

theorem rep_dot (M : Matrix I J ℝ) (a : Total I) (b : Total J) :
    rep M a ⬝ᵥ b = a ⬝ᵥ rep Mᵀ b := by
  conv_lhs => rw [← expand a,map_sum,sum_dotProduct]
  conv_rhs => rw [← expand a,sum_dotProduct]
  apply Finset.sum_congr rfl
  intro p _
  rw [rep_embed,dot_embed,dot_embed,rep_project,Compound.transpose,transpose_transpose,
    dotProduct_comm,Matrix.dotProduct_mulVec,vecMul_transpose,dotProduct_comm]

theorem rep_pos (h : B.PosDef) {a : Total I} (ha : a ≠ 0) : 0 < a ⬝ᵥ rep B a := by
  rw [dot_expand]
  have ht (p : ℕ) : project p a ⬝ᵥ project p (rep B a) =
      eval (lift p B) (project p a) := by
    rw [rep_project,← Compound.transpose,h.isHermitian.isSymm.eq]
    rfl
  simp_rw [ht]
  obtain ⟨s,hs⟩ := Function.ne_iff.mp ha
  apply Finset.sum_pos' (fun i _ => eval_nonneg (lift_psd _ h.posSemidef) _)
  refine ⟨s.card,Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ s)),
    eval_pos (lift_pd _ h) ?_⟩
  exact fun he => hs (congrFun he ⟨s,rfl⟩)

end Bochner
end Paper
end
