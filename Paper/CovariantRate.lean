module

public import Paper.MetricField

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

namespace Field
open Jet
variable {F : Field X I} {a b : X → Total I} {α β : Total I}

/-! ## Product rules for forms in a moving frame -/

def Cov (F : Field X I) (x : X) (i : I) (a : X → Total I) (α : Total I) :=
  Rate x (F.e i) a (α + slot (F.conn i x) (a x))

theorem cov (F : Field X I) (ha : ContDiffAt ℝ ∞ a x) (i : I) : F.Cov x i a (F.nabla a x i) := by
  rw [Cov,nabla,sub_add_cancel]
  exact rate ha _

theorem Cov.smooth (h : F.Cov x i a α) : ContDiffAt ℝ ∞ a x := Rate.smooth h

theorem Cov.eq (h : F.Cov x i a α) : F.nabla a x i = α := by
  rw [nabla,Rate.eq h,add_sub_cancel_right]

theorem Cov.add (h : F.Cov x i a α) (g : F.Cov x i b β) :
    F.Cov x i (fun y => a y + b y) (α+β) := by
  rw [Cov,map_add,add_add_add_comm]
  exact Rate.add h g

omit [LinearOrder J] in
theorem Cov.sum {a : J → X → Total I} {α : J → Total I}
    (h : ∀ j, F.Cov x i (a j) (α j)) :
    F.Cov x i (fun y => ∑ j, a j y) (∑ j, α j) := by
  rw [Cov,map_sum,← Finset.sum_add_distrib]
  exact Rate.sum h

theorem Cov.smul (h : F.Cov x i a α) (g : Rate x (F.e i) c r) :
    F.Cov x i (fun y => c y • a y) (r • a x + c x • α) := by
  have hh := g.smul h
  rw [Cov,map_smul]
  rw [smul_add,add_comm,← add_assoc] at hh
  exact hh

theorem Cov.epsilon (h : F.Cov x i a α) (j : I) :
    F.Cov x i (fun y => eps j (a y))
      (eps j α + eps j (slot (F.conn i x) (a x)) - slot (F.conn i x) (eps j (a x))) := by
  rw [Cov,sub_add_cancel,← map_add]
  exact Rate.linear h (eps j)

theorem Cov.contract {V : X → I → ℝ} {d : I → ℝ} (h : F.Cov x i a α)
    (g : Rate x (F.e i) V d) :
    F.Cov x i (fun y => insertOp (V y) (a y))
      (insertOp (V x) α + insertOp (d + F.conn i x *ᵥ V x) (a x)) := by
  have hh := (g.linear insertOp).apply h
  rw [Cov,map_add,_root_.add_apply]
  rw [map_add,move_insert] at hh
  convert hh using 1
  abel

theorem Valid.differentiated (h : F.Valid x) (ha : ContDiffAt ℝ ∞ a x) (i : I) :
    ContDiffAt ℝ ∞ (fun y => F.nabla a y i) x :=
  (part_smooth ha _).sub (((rate (h.coefficients i) (F.e i)).linear slot).smooth.clm_apply ha)

theorem Valid.curvature_action (h : F.Valid x) (ha : ContDiffAt ℝ ∞ a x) (i j : I) :
    F.second a x i j - F.second a x j i = Bochner.curvature (F.jet x).A i j (a x) := by
  have hd (i j : I) := (rate (part_smooth ha (F.e j)) (F.e i)).sub
    (((rate (h.coefficients j) (F.e i)).linear slot).apply (rate ha (F.e i)))
  have hh (i j : I) : part (F.e i) (fun y => F.nabla a y j) x =
      part (F.e i) (part (F.e j) a) x -
        (slot (part (F.e i) (F.conn j) x) (a x) + slot (F.conn j x) (part (F.e i) a x)) :=
    (hd _ _).eq
  have hm := congrArg (fun T : Op I => T (a x)) (comm_slots (F.conn i x) (F.conn j x))
  simp only [_root_.sub_apply,mul_apply_eq_comp] at hm
  rw [second,second,nabla,hh]
  nth_rw 2 [nabla]
  rw [hh,parts_commute ha,← gauss_slot,← h.curvature i j]
  simp only [nabla,map_sub,map_add,_root_.neg_apply,_root_.sub_apply,_root_.add_apply]
  rw [sub_eq_iff_eq_add.mp hm]
  abel

end Field

end Bochner
end Paper
end
