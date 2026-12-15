module

public import Paper.Decomposable

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Compound

variable {I J K : Type*} [LinearOrder I] [LinearOrder J] [LinearOrder K]
    [Fintype I] [Fintype J] [Fintype K] {p : ℕ}

open scoped MatrixOrder

/-! ## A nonsingular coordinate minor by Cauchy–Binet -/

theorem pick_rows {A : Matrix I (Fin p) ℝ} {B : Matrix (Fin p) I ℝ} (he : B*A=1) :
    ∃ t : Idx I p, IsUnit (A.submatrix (pick t) id) := by
  by_contra! h
  have hz : (lift p B * lift p A) (full p) (full p) = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    have hd : (A.submatrix (pick t) id).det = 0 := by
      simpa [Matrix.isUnit_iff_isUnit_det] using h t
    rw [entry A,full_pick]
    exact mul_eq_zero_of_right _ hd
  rw [← mul,he,one,Matrix.one_apply_eq] at hz
  exact one_ne_zero hz

theorem select_rows (F : (Fin p → ℝ) →ₗ[ℝ] I → ℝ) (hf : Function.Injective F) :
    ∃ t : Idx I p, Function.Injective (fun x i => F x (pick t i)) := by
  obtain ⟨L,hL⟩ := F.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  obtain ⟨t,ht⟩ := pick_rows (A:=LinearMap.toMatrix' F) (B:=LinearMap.toMatrix' L)
    (by rw [← LinearMap.toMatrix'_comp,hL,LinearMap.toMatrix'_id])
  refine ⟨t,fun x y h => Matrix.mulVec_injective_of_isUnit ht ?_⟩
  funext i
  have h' : F x (pick t i) = F y (pick t i) := congrFun h i
  rw [← LinearMap.toMatrix'_mulVec F x,← LinearMap.toMatrix'_mulVec F y] at h'
  exact h'

end Compound
end Paper
end
