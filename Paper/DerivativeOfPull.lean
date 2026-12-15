module

public import Paper.ExteriorVelocity
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul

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

/-! ## Differentiation in the metric and the slots at the same time -/

variable {M : ℝ → Matrix I J ℝ} {a : ℝ → Total I} {u : Total I} {t : ℝ}

theorem rep_iot_sum (M : Matrix I J ℝ) (a : Total I) (i : J) :
    iot i (rep M a) = ∑ k : I, M k i • rep M (iot k a) := by
  rw [rep_iot]
  simp only [insert_eq,_root_.sum_apply,_root_.smul_apply,Matrix.transpose_apply,map_sum,map_smul]

theorem velocity_deriv (A : Matrix I I ℝ) (D : Matrix J J ℝ)
    (h : ∀ i j, HasDerivAt (fun x => M x i j) ((A * M t + M t * D) i j) t)
    (ha : HasDerivAt a u t) :
    HasDerivAt (fun x => rep (M x) (a x)) (velocity A D (M t) (a t) + rep (M t) u) t := by
  rw [hasDerivAt_pi]
  intro s
  induction s using Finset.induction_on generalizing a u with
  | empty =>
    simp only [rep_empty,Pi.add_apply,velocity,slot_empty,zero_add]
    exact hasDerivAt_pi.mp ha ∅
  | @insert i s hi ih =>
    have hg (k : I) : HasDerivAt (fun x => iot k (a x)) (iot k u) t :=
      (iot k).hasFDerivAt.comp_hasDerivAt t ha
    have he (k : I) := (h k i).mul (ih (hg k))
    have hs := HasDerivAt.fun_sum (u:=Finset.univ) fun k _ => he k
    simp only [Pi.add_apply,mul_add,← add_assoc,
      Finset.sum_add_distrib] at hs
    rw [front hi (velocity A D (M t) (a t) + rep (M t) u),map_add,velocity_sum,rep_iot_sum]
    simp only [front hi,rep_iot_sum,Finset.sum_apply,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,Finset.sum_add_distrib]
    apply HasDerivAt.const_mul
    convert hs using 1
    abel

theorem rep_contDiffAt {N : X → Matrix I J ℝ} {b : X → Total I} {x : X} {n : WithTop ℕ∞}
    (h : ∀ i j, ContDiffAt ℝ n (fun x => N x i j) x) (ha : ContDiffAt ℝ n b x) :
    ContDiffAt ℝ n (fun y => rep (N y) (b y)) x := by
  rw [contDiffAt_pi]
  intro s
  induction s using Finset.induction_on generalizing b with
  | empty =>
    simp only [rep_empty]
    exact contDiffAt_pi.mp ha ∅
  | @insert i s hi ih =>
    simp only [front hi,rep_iot_sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact contDiffAt_const.mul (ContDiffAt.sum fun k _ =>
      (h k i).mul (ih ((iot k).contDiff.contDiffAt.comp x ha)))

end Bochner
end Paper
end
