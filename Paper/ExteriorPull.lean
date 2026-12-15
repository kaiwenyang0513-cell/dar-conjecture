module

public import Paper.ContractionCoordinates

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

/-! ## Pullback in every exterior degree -/

def rep (M : Matrix I J ℝ) : Total I →L[ℝ] Total J := LinearMap.toContinuousLinearMap {
  toFun a s := ((lift s.card M)ᵀ *ᵥ project s.card a) ⟨s,rfl⟩
  map_add' := by
    intro a b
    ext s
    simp only [map_add,Matrix.mulVec_add,Pi.add_apply]
  map_smul' := by
    intro c a
    ext s
    simp only [map_smul,Matrix.mulVec_smul,Pi.smul_apply,RingHom.id_apply] }

theorem rep_project (M : Matrix I J ℝ) (a : Total I) (p : ℕ) :
    project p (rep M a) = (lift p M)ᵀ *ᵥ project p a := by
  ext s
  obtain ⟨s,h⟩ := s
  change s.card = p at h
  subst p
  rfl

omit [LinearOrder I] in
theorem project_separates {a b : Total I}
    (h : ∀ p, project p a = project p b) : a = b := by
  funext s
  exact congrFun (h s.card) ⟨s,rfl⟩

omit [LinearOrder I] in
theorem Grade.zero_at {a : Total I} (h : Grade p a) {q : ℕ} (hq : q ≠ p) :
    project q a = 0 := by
  funext s
  exact h s.val ((show s.val.card = q from s.property).trans_ne hq)

theorem Grade.rep {a : Total I} (h : Grade p a) (M : Matrix I J ℝ) : Grade p (rep M a) := by
  intro s hs
  have he := rep_project M a s.card
  rw [h.zero_at hs,mulVec_zero] at he
  exact congrFun he ⟨s,rfl⟩

theorem rep_embed (M : Matrix I J ℝ) (v : Idx I p → ℝ) :
    rep M (embed p v) = embed p ((lift p M)ᵀ *ᵥ v) := by
  conv_lhs => rw [← ((homogeneous v).rep M).recover,rep_project,project_embed]

theorem rep_one : rep (1 : Matrix I I ℝ) = 1 := by
  apply ContinuousLinearMap.ext
  intro a
  apply project_separates
  intro p
  rw [rep_project,Compound.one,transpose_one,one_mulVec]
  rfl

theorem rep_mul {K : Type*} [Fintype K] [LinearOrder K] (M : Matrix I J ℝ) (N : Matrix J K ℝ) :
    rep (M*N) = (rep N).comp (rep M) := by
  apply ContinuousLinearMap.ext
  intro a
  apply project_separates
  intro p
  rw [ContinuousLinearMap.comp_apply,rep_project,rep_project,rep_project,
    Compound.mul,transpose_mul,Matrix.mulVec_mulVec]

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

theorem coefficients_pull (b : Basis I ℝ X) (c : Basis J ℝ Y) (L : X →L[ℝ] Y) (a : Form Y p) :
    coefficients b p (a.compContinuousLinearMap L) =
      (lift p (LinearMap.toMatrix b c L.toLinearMap))ᵀ *ᵥ coefficients c p a := by
  ext s
  change a.toAlternatingMap (L ∘ (b ∘ pick s)) = _
  rw [decompose c,mulVec,dotProduct]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.transpose_apply,Compound.entry,← Matrix.det_transpose (Matrix.of _)]
  apply congrArg (fun M : Matrix (Fin p) (Fin p) ℝ => M.det * a (c ∘ pick t))
  ext i j
  rw [Matrix.submatrix_apply,LinearMap.toMatrix_apply]
  rfl

theorem components_pull (b : Basis I ℝ X) (c : Basis J ℝ Y) (L : X →L[ℝ] Y) (a : Form Y p) :
    components b p (a.compContinuousLinearMap L) =
      rep (LinearMap.toMatrix b c L.toLinearMap) (components c p a) := by
  simp only [components,ContinuousLinearMap.comp_apply,rep_embed,coefficients_pull b c L a]

end Bochner
end Paper
end
