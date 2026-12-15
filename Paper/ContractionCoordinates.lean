module

public import Paper.FormBasis
public import Paper.AlternatingIndices
public import Paper.SlotCommutators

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

open Nerve

/-! ## Coordinate expressions for contraction with a vector -/

variable [FiniteDimensional ℝ X]

def components (b : Basis I ℝ X) (p : ℕ) : Form X p →L[ℝ] Total I :=
  (embed p).comp (coefficients b p)

theorem comp_at (b : Basis I ℝ X) (a : Form X p) (s : Idx I p) :
    components b p a s.val = a (b ∘ pick s) := by
  change embed p (coefficients b p a) s.val = _
  rw [embed_apply,dite_eq_left (show s.val.card = p from s.property)]
  rfl

theorem comp_grade (b : Basis I ℝ X) (a : Form X p) :
    Grade p (components b p a) := homogeneous _

theorem eq_components (b : Basis I ℝ X) (a : Form X p) :
    project p (components b p a) = coefficients b p a := project_embed _

theorem comp_insert_basis (b : Basis I ℝ X) (a : Form X (p+1)) (i : I) :
    components b p (a.curryLeft (b i)) = iot i (components b (p+1) a) := by
  ext s
  change components _ _ _ _ = downAt i _ _
  by_cases hi : i ∈ s
  · rw [downAt,ite_eq_left hi]
    by_cases hs : s.card = p
    · let t : Idx I p := ⟨s,hs⟩
      obtain ⟨k,hk⟩ := (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t i).mpr hi
      change components _ _ _ t.val = _
      rw [comp_at,ContinuousAlternatingMap.curryLeft_apply_apply]
      exact a.map_eq_zero_of_eq _ (i:=0) (j:=k.succ) (by simp [pick,hk]) (Fin.succ_ne_zero k).symm
    exact comp_grade _ _ s hs
  rw [downAt,ite_eq_right hi]
  by_cases hs : s.card = p
  · let u : Idx I (p+1) := ⟨insert i s,by change (insert i s).card = p+1; rw [Finset.card_insert_of_notMem hi,hs]⟩
    obtain ⟨k,hk⟩ := (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem u i).mpr
      (Finset.mem_insert_self _ _)
    change pick u k = i at hk
    have he : (remove u k).val = s := by
      change u.val.erase (pick u k) = s
      rw [hk]
      exact Finset.erase_insert hi
    have h₁ : sign i s = (-1:ℝ)^k.val := by
      have hh := sign_pick u k
      rw [hk] at hh
      exact (sign_insert (i:=i) (s:=s) le_rfl).symm.trans hh
    rw [← he,comp_at,drop_eval,he,h₁]
    change _ = _ • components _ _ _ u.val
    rw [comp_at,smul_eq_mul,← permute_front,Function.comp_apply,hk]
  have hh : (insert i s).card ≠ p+1 := by
    rw [Finset.card_insert_of_notMem hi]
    exact mt Nat.succ.inj hs
  rw [comp_grade _ _ _ hs,comp_grade _ _ _ hh,smul_zero]

theorem comp_insert (b : Basis I ℝ X) (a : Form X (p+1)) (v : X) :
    components b p (a.curryLeft v) = insertOp (b.equivFun v) (components b (p+1) a) := by
  conv_lhs => rw [← b.sum_equivFun v]
  simp only [map_sum,map_smul,comp_insert_basis,insert_eq,_root_.sum_apply,_root_.smul_apply]

theorem insert_zero_grade (b : Basis I ℝ X) (a : Form X 0) (v : I → ℝ) :
    insertOp v (components b 0 a) = 0 := by
  have hz (i : I) : iot i (components b 0 a) = 0 := by
    ext s
    change downAt i _ _ = 0
    have hn : (insert i s).card ≠ 0 :=
      (Finset.card_pos.mpr (Finset.insert_nonempty i s)).ne'
    simp [downAt,comp_grade b a _ hn]
  simp only [insert_eq,_root_.sum_apply,_root_.smul_apply,hz,smul_zero,Finset.sum_const_zero]

end Bochner
end Paper
end
