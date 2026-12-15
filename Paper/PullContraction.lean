module

public import Paper.GradeMetric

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

/-! ## Naturality and adjunction of the two exterior operators -/

theorem insert_single (i : I) : insertOp (Pi.single i 1) = iot i := by
  simp [insert_eq,Pi.single_apply,ite_smul]

theorem project_components (b : Basis I ℝ X) [FiniteDimensional ℝ X]
    (v : Idx I p → ℝ) : components b p (reconstruct b p v) = embed p v := by
  simp only [components,ContinuousLinearMap.comp_apply,coefficients_reconstruct]

theorem comp_commute (b : Basis I ℝ X) [FiniteDimensional ℝ X] (c : Basis J ℝ Y)
    [FiniteDimensional ℝ Y] (f : X →L[ℝ] Y) (v : X) (a : Form Y p) :
    insertOp (b.equivFun v) (rep (LinearMap.toMatrix b c f.toLinearMap) (components c p a)) =
      rep (LinearMap.toMatrix b c f.toLinearMap) (insertOp (c.equivFun (f v)) (components c p a)) := by
  rw [← components_pull]
  cases p with
  | zero => rw [insert_zero_grade,insert_zero_grade,map_zero]
  | succ p =>
    rw [← comp_insert,← comp_insert,← components_pull]
    congr 1
    ext u
    simp only [ContinuousAlternatingMap.curryLeft_apply_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext i
    cases i using Fin.cases <;> simp

theorem rep_insert (M : Matrix I J ℝ) (a : Total I) (v : J → ℝ) :
    insertOp v (rep M a) = rep M (insertOp (M *ᵥ v) a) := by
  let b := Pi.basisFun ℝ J
  let c := Pi.basisFun ℝ I
  let f := (Matrix.toLin b c M).toContinuousLinearMap
  have hb : b.equivFun v = v := by ext;exact Pi.basisFun_repr _ _ _ _
  have hc : c.equivFun (f v) = M *ᵥ v := by
    have hh := LinearMap.toMatrix_mulVec_repr b c (Matrix.toLin b c M) v
    rw [LinearMap.toMatrix_toLin] at hh
    rw [← hb]
    exact hh.symm
  rw [← expand a]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro p _
  have hm : LinearMap.toMatrix b c f.toLinearMap = M := LinearMap.toMatrix_toLin _ _ _
  have hh := comp_commute b c f v (reconstruct c p (project p a))
  rwa [hm,hb,hc,project_components] at hh

theorem wedge_dot (v : I → ℝ) (a b : Total I) :
    wedge v a ⬝ᵥ b = a ⬝ᵥ insertOp v b := by
  simp only [wedge_eq,insert_eq,_root_.sum_apply,_root_.smul_apply,sum_dotProduct,
    dotProduct_sum,smul_dotProduct,dotProduct_smul,eps_dot]

theorem rep_wedge (M : Matrix I J ℝ) (a : Total I) (v : I → ℝ) :
    rep M (wedge v a) = wedge (Mᵀ *ᵥ v) (rep M a) := by
  rw [← sub_eq_zero]
  apply dotProduct_eq_zero
  intro b
  rw [sub_dotProduct,rep_dot,wedge_dot,rep_insert,wedge_dot,rep_dot,sub_self]

theorem rep_iot (M : Matrix I J ℝ) (a : Total I) (i : J) :
    iot i (rep M a) = rep M (insertOp (Mᵀ i) a) := by
  rw [← insert_single,rep_insert,mulVec_single_one]
  rfl

end Bochner
end Paper
end
