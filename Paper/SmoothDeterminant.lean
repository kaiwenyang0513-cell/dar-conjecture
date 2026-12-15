module

public import Paper.SmallDiffeomorphism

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

open scoped Matrix.Norms.Operator MatrixOrder
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x v : X} {f g : X → Y} {u w : Y} {c : X → ℝ} {r : ℝ}

/-! ## Smoothness of coordinate determinants and exterior powers -/

variable {n : WithTop ℕ∞}

omit [LinearOrder I] [Fintype I] in
theorem product_smooth {f : X → I → ℝ} (h : ∀ i, ContDiffAt ℝ n (fun x => f x i) x)
    (S : Finset I) : ContDiffAt ℝ n (fun x => ∏ i ∈ S, f x i) x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact contDiffAt_const
  | @insert i S hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih

theorem det_smooth {L : X → Matrix I I ℝ}
    (h : ∀ i j, ContDiffAt ℝ n (fun x => L x i j) x) :
    ContDiffAt ℝ n (fun x => (L x).det) x := by
  simp only [Matrix.det_apply']
  apply ContDiffAt.sum
  intro σ _
  exact contDiffAt_const.mul (product_smooth (f:=fun x i => L x (σ i) i)
    (fun i => h _ _) _)

theorem rep_smooth {L : X → Matrix I J ℝ}
    (h : ∀ i j, ContDiffAt ℝ n (fun x => L x i j) x) :
    ContDiffAt ℝ n (fun x => rep (L x)) x := by
  rw [← contDiffWithinAt_univ,contDiffWithinAt_clm_apply]
  exact fun z => (rep_contDiffAt h (b:=fun _ => z) contDiffAt_const).contDiffWithinAt

variable [FiniteDimensional ℝ Y] {T : X → Y →L[ℝ] Y}

theorem coord_smooth (b : Basis I ℝ Y) (h : ContDiffAt ℝ n T x) (i j : I) :
    ContDiffAt ℝ n (fun x => LinearMap.toMatrix b b (T x).toLinearMap i j) x := by
  simp only [LinearMap.toMatrix_apply]
  exact (b.coord i).toContinuousLinearMap.contDiff.contDiffAt.comp x
    (h.clm_apply (contDiffAt_const (c:=b j)))

theorem jac_smooth (b : Basis I ℝ Y) (h : ContDiffAt ℝ n T x) :
    ContDiffAt ℝ n (fun x => (T x).det) x := by
  have ht := det_smooth (L:=fun x => LinearMap.toMatrix b b (T x).toLinearMap)
    (coord_smooth b h)
  simpa only [LinearMap.det_toMatrix,ContinuousLinearMap.det] using ht

theorem abs_jac_smooth (b : Basis I ℝ Y) (h : ContDiffAt ℝ n T x) (he : T x = 1) :
    ContDiffAt ℝ n (fun x => |(T x).det|) x := by
  have hp : 0 < (T x).det := by
    rw [he]
    change 0 < LinearMap.det (LinearMap.id : Y →ₗ[ℝ] Y)
    rw [LinearMap.det_id]
    exact zero_lt_one
  exact (jac_smooth b h).congr_of_eventuallyEq
    (((jac_smooth b h).continuousAt.eventually (lt_mem_nhds hp)).mono
      fun _ hi => abs_of_pos hi)

theorem inv_jac_smooth (h : ContDiffAt ℝ n T x) (he : T x = 1) :
    ContDiffAt ℝ n (fun x => (T x).inverse) x := by
  have hi : ContDiffAt ℝ n ContinuousLinearMap.inverse (T x) := by
    rw [he]
    exact contDiffAt_map_inverse (ContinuousLinearEquiv.refl ℝ Y)
  exact hi.comp x h

end Bochner
end Paper
end
