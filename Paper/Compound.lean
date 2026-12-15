module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Compound

variable {I J K : Type*} [LinearOrder I] [LinearOrder J] [LinearOrder K]
    [Fintype I] [Fintype J] [Fintype K] {p : ℕ}

/-! ## Exterior matrices and the Cauchy–Binet formula

The rows and columns are subsets ordered internally by their increasing
enumerations. This convention fixes the signs of all minors. -/

abbrev Idx (I : Type*) (p : ℕ) := Set.powersetCard I p

def pick (s : Idx I p) := Set.powersetCard.ofFinEmbEquiv.symm s

def lift (p : ℕ) (A : Matrix I J ℝ) : Matrix (Idx I p) (Idx J p) ℝ :=
  Matrix.of fun s t => (A.submatrix (pick s) (pick t)).det

omit [Fintype I] [Fintype J] in
theorem entry (A : Matrix I J ℝ) (s : Idx I p) (t : Idx J p) :
    lift p A s t = (A.submatrix (pick s) (pick t)).det := rfl

omit [Fintype I] [Fintype J] in
theorem transpose (p : ℕ) (A : Matrix I J ℝ) : lift p Aᵀ = (lift p A)ᵀ := by
  ext s t
  exact det_transpose (A.submatrix (pick t) (pick s))

def standard (I : Type*) [LinearOrder I] [Fintype I] (p : ℕ) :=
  (Pi.basisFun ℝ I).exteriorPower p

theorem toMatrix (p : ℕ) (A : Matrix I J ℝ) :
    lift p A = LinearMap.toMatrix (standard J p) (standard I p)
      (exteriorPower.map p A.toLin') := by
  ext s t
  rw [entry,LinearMap.toMatrix_apply,standard,standard,
    exteriorPower.basis_repr_apply,exteriorPower.basis_apply,exteriorPower.ιMulti_family,
    exteriorPower.map_apply_ιMulti,exteriorPower.ιMultiDual_apply_ιMulti,
    ← det_transpose (A.submatrix _ _)]
  congr 1
  ext i j
  simp [pick,Matrix.toLin'_apply]

theorem mul (p : ℕ) (A : Matrix I J ℝ) (B : Matrix J K ℝ) :
    lift p (A*B) = lift p A * lift p B := by
  rw [toMatrix,toMatrix,toMatrix,Matrix.toLin'_mul,exteriorPower.map_comp,LinearMap.toMatrix_comp _ (standard J p)]

theorem one (p : ℕ) : lift p (1 : Matrix I I ℝ) = 1 := by
  rw [toMatrix,Matrix.toLin'_one,exteriorPower.map_id,LinearMap.toMatrix_id]

omit [Fintype I] [Fintype J] in
theorem scale (p : ℕ) (A : Matrix I J ℝ) (a : ℝ) :
    lift p (a • A) = a^p • lift p A := by
  ext s t
  change (a • A.submatrix (pick s) (pick t)).det = a^p * (A.submatrix (pick s) (pick t)).det
  rw [det_smul,Fintype.card_fin]

omit [Fintype I] in
theorem pick_mem (s : Idx I p) (i : Fin p) : pick s i ∈ s :=
  (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp (mem_range_self _)

def weights (p : ℕ) (v : I → ℝ) (s : Idx I p) := ∏ i, v (pick s i)

omit [Fintype I] in
theorem on_diagonal (p : ℕ) (v : I → ℝ) :
    lift p (diagonal v) = diagonal (weights p v) := by
  ext s t
  rw [entry,diagonal_apply]
  split
  · next he =>
      subst t
      have hd : (diagonal v).submatrix (pick s) (pick s) = diagonal (v ∘ pick s) := by
        ext i j
        simp only [submatrix_apply,diagonal_apply,Function.comp_apply,(pick s).injective.eq_iff]
      rw [hd,det_diagonal]
      rfl
  · next hn =>
      obtain ⟨x,h₁,h₂⟩ := (powersetCard.exists_mem_notMem_iff_ne s t).mp hn
      obtain ⟨i,rfl⟩ := (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s x).mpr h₁
      apply det_eq_zero_of_row_eq_zero i
      intro j
      rw [submatrix_apply,diagonal_apply,ite_eq_right]
      exact fun he => h₂ (he.symm ▸ pick_mem t j)

end Compound
end Paper
end
