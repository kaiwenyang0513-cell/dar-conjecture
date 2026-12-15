module

public import Paper.FirstOrder

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Compound

open scoped MatrixOrder

variable {I J : Type*} [Fintype I] [Fintype J] {A B : Matrix I I ℝ}

/-! ## Differentiating a form and applying a fixed congruence -/

def DMat (F : ℝ → Matrix I J ℝ) (H : Matrix I J ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun t => F t i j) (H i j) 0

variable {F : ℝ → Matrix I I ℝ} {H : Matrix I I ℝ}

omit [Fintype I] in
theorem DMat.hermitian (h : DMat F H) (hf : ∀ᶠ t in 𝓝 0, (F t).IsHermitian) :
    H.IsHermitian := by
  rw [isHermitian_iff_isSymm]
  ext i j
  rw [transpose_apply]
  exact (h j i).unique ((h i j).congr_of_eventuallyEq
    (hf.mono fun t ht => congrFun (congrFun ht.isSymm.eq i) j))

omit [Fintype J] in
theorem DMat.congr (h : DMat F H) (M : Matrix I J ℝ) :
    DMat (fun t => Mᵀ * F t * M) (Mᵀ * H * M) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun k _ => (HasDerivAt.fun_sum fun l _ =>
    (h l k).const_mul (Mᵀ i l)).mul_const _

theorem DMat.lift_eval [LinearOrder I] {p : ℕ}
    (h : DMat F H) (ω : Idx I p → ℝ) {G : ℝ → Matrix I I ℝ}
    (g : DMat G H) (he : F 0 = G 0) :
    Same (fun t => eval (lift p (F t)) ω) (fun t => eval (lift p (G t)) ω) := by
  have hm (s u : Idx I p) : Same (fun t => lift p (F t) s u) (fun t => lift p (G t) s u) := by
    refine Same.det (F := fun t => (F t).submatrix (pick s) (pick u))
      (G := fun t => (G t).submatrix (pick s) (pick u)) ?_
    exact fun i j => ⟨congrArg (fun M => M (pick s i) (pick u j)) he,_,h _ _,g _ _⟩
  unfold eval
  simp only [mulVec,dotProduct]
  exact Same.sum fun i => (Same.const _).mul (Same.sum fun j => (hm i j).mul (Same.const _))

omit [Fintype I] in
theorem DMat.tangent [DecidableEq I] (v : I → ℝ) :
    DMat (fun t => diagonal (fun i => 1+t*v i)) (diagonal v) := by
  intro i j
  by_cases he : i = j
  · subst j
    simp only [diagonal_apply_eq]
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add 1)
  · simpa only [diagonal_apply_ne _ he] using hasDerivAt_const (0 : ℝ) (0 : ℝ)

end Compound
end Paper
end
