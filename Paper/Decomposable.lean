module

public import Paper.LogEnergy

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Compound

variable {I J K : Type*} [LinearOrder I] [LinearOrder J] [LinearOrder K]
    [Fintype I] [Fintype J] [Fintype K] {p : ℕ}

open scoped MatrixOrder

/-! ## Decomposable forms in coordinates -/

/-- Indices of the unique maximal minor of a matrix with p columns. -/
def full (p : ℕ) : Idx (Fin p) p :=
  Set.powersetCard.ofFinEmbEquiv (OrderIso.refl _).toOrderEmbedding

theorem full_pick (p : ℕ) : pick (full p) = (OrderIso.refl _).toOrderEmbedding :=
  Equiv.symm_apply_apply _ _

/-- The column of the maximal minors is the wedge of the p columns. -/
def Simple (ω : Idx I p → ℝ) : Prop :=
  ∃ F : Matrix I (Fin p) ℝ, ω = (lift p F).col (full p)

omit [Fintype I] [Fintype J] in
theorem column_simple (T : Matrix I J ℝ) (s : Idx J p) : Simple ((lift p T).col s) := by
  refine ⟨T.submatrix id (pick s),?_⟩
  funext t
  rw [col_apply,col_apply,entry,entry,full_pick]
  rfl

theorem single_simple (s : Idx I p) : Simple (Pi.single s 1) := by
  simpa only [one,← mulVec_single_one,one_mulVec] using
    column_simple (1 : Matrix I I ℝ) s

theorem Simple.map {ω : Idx J p → ℝ} (h : Simple ω) (T : Matrix I J ℝ) :
    Simple (lift p T *ᵥ ω) := by
  obtain ⟨F,rfl⟩ := h
  refine ⟨T*F,?_⟩
  rw [mul,← mulVec_single_one,← mulVec_single_one,mulVec_mulVec]

theorem pullback_recover {M : Matrix J I ℝ} {N : Matrix I J ℝ} (h : M * N = 1)
    (η : Idx J p → ℝ) : lift p Nᵀ *ᵥ lift p Mᵀ *ᵥ η = η := by
  rw [mulVec_mulVec,← mul,← transpose_mul,h,transpose_one,one,one_mulVec]

end Compound
end Paper
end
