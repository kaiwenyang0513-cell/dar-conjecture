module

public import Paper.Simultaneous
public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Compound

variable {I J K : Type*} [LinearOrder I] [LinearOrder J] [LinearOrder K]
    [Fintype I] [Fintype J] [Fintype K] {p : ℕ}

open scoped MatrixOrder

variable {q : ℕ} (h : p + q = Fintype.card I)

/-! ## The Euclidean Hodge star in the ordered subset bases -/

def topSlot : Idx I (p+q) := ⟨Finset.univ, by simp [h]⟩

def hodge : Matrix (Idx I q) (Idx I p) ℝ :=
  Matrix.of fun t s => if s = powersetCard.compl h t then powersetCard.sign s • (1:ℝ) else 0

theorem hodge_orthogonal : (hodge h)ᵀ * hodge h = 1 := by
  ext s u
  rw [Matrix.mul_apply, Finset.sum_eq_single ((powersetCard.compl h).symm s)]
  · simp only [transpose_apply, hodge, of_apply, Equiv.apply_symm_apply, ↓reduceIte, one_apply]
    by_cases hs : s = u
    · subst u
      rcases Int.units_eq_one_or (powersetCard.sign s) with he|he <;> simp [he]
    · simp [hs, Ne.symm hs]
  · intro i _ hi
    have hn : s ≠ powersetCard.compl h i := fun he => hi (by rw [he, Equiv.symm_apply_apply])
    simp [hodge, hn]
  · simp

abbrev pairing :=
  (exteriorPower.wedge ℝ (I → ℝ) p q).compr₂ ((standard I (p+q)).coord (topSlot h))

theorem hodge_entry (t : Idx I q) (s : Idx I p) :
    hodge h t s = pairing h (standard I p s) (standard I q t) := by
  rw [hodge,of_apply,pairing,LinearMap.compr₂_apply]
  by_cases hd : Disjoint s.val t.val
  · rw [ite_eq_left ((powersetCard.disjoint_iff_eq_compl h).mp hd)]
    have hu : s.val ∪ t.val = Finset.univ :=
      Finset.eq_univ_of_card _ (by simp [hd,h])
    have he : exteriorPower.wedge ℝ (I → ℝ) p q (standard I p s) (standard I q t) =
        powersetCard.sign s • standard I (p+q) (topSlot h) := by
      apply Subtype.ext
      rw [standard,standard,exteriorPower.wedge_apply_of_disjoint (Pi.basisFun ℝ I) h hd,
        hu,SetLike.val_smul_of_tower,standard,← ExteriorAlgebra.basis_eq_coe_basis]
      rfl
    rw [he,map_zsmul_unit]
    simp [Basis.coord_apply]
  · rw [ite_eq_right (mt (powersetCard.disjoint_iff_eq_compl h).mpr hd),
      standard,standard,standard,exteriorPower.wedge_apply_of_not_disjoint (Pi.basisFun ℝ I) hd,map_zero]

end Compound
end Paper
end
