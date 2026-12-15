module

public import Paper.MetricDrift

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
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Matrix.Norms.Operator MatrixOrder
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x v : X} {f g : X → Y} {u w : Y} {c : X → ℝ} {r : ℝ}

namespace Model
open MeasureTheory Minimum Jet
variable {t s ε : ℝ} {K U : Set X} {L : Set ℝ} {F : Field X I}

open Paper.Barrier
variable {G : Model X I} {z : ℝ × X}

/-! ## Differentiation in every covariant slot at fixed normal -/

theorem time_pull (H : G.Valid (t,x)) (a : Total I) :
    HasDerivAt (fun r : ℝ => rep (G.co (t+r,x)) a)
      (rep (G.co (t,x)) (-slot (G.co (t,x)*G.curvature (t,x)) a)) 0 := by
  let L := fun r : ℝ => G.co (t+r,x)
  let B := G.co (t,x)
  let T := B*G.curvature (t,x)
  have hc : L 0 = B := by simp [L,B]
  have h (i j : I) : HasDerivAt (fun r => L r i j)
      ((-T * L 0 + L 0 * (0 : Matrix I I ℝ)) i j) 0 := by
    rw [hc,Matrix.mul_zero,add_zero,Matrix.neg_mul]
    have hh := (rate H.inverse (1,0)).entry i j
    have ht := hh.along
    rw [H.time] at ht
    simpa only [Prod.mk_add_mk,Prod.smul_mk,smul_zero,smul_eq_mul,mul_one,add_zero] using! ht
  have hu := velocity_deriv (-T) 0 (M:=L) h (hasDerivAt_const _ a)
  simpa only [velocity,hc,map_neg,map_zero,_root_.zero_apply,_root_.neg_apply,zero_add,
    add_zero] using! hu

theorem time_matrix (H : G.Valid (t,x)) (a : Total I) :
    HasDerivAt (fun r : ℝ => G.matrix (t+r,x) a)
      (G.matrix (t,x) (energyRate (G.co (t,x)) (G.curvature (t,x)) a)) 0 := by
  have ht := rate_time H.mass
  rw [H.timeMass] at ht
  have hh := ht.smul (time_pull H a)
  change HasDerivAt (fun r : ℝ => G.mass (t+r,x) • rep (G.co (t+r,x)) a) _ _
  convert hh using 1
  simp only [matrix,energyRate,_root_.smul_apply,_root_.sub_apply,map_sub,map_smul,map_neg,
    smul_neg,add_zero,smul_smul,show (1 : Op I) a = a from rfl]
  rw [mul_comm (G.mass _)]
  abel

variable [FiniteDimensional ℝ X] {P : Periods X p}

theorem change (H : G.Valid (t,x)) (P : Periods X p) (s ε : ℝ) (a : Total I) :
    ((G.family.expand G.e P s).differential G.e t).changeOp 1 0 x a =
      G.matrix (t,x) ((G.field t s ε).change x a) := by
  have hu := Family.matrix_time (G:=G.family.expand G.e P s) (t:=t) (x:=x)
    H.matrix G.e 1
  have hv := hu.clm_apply (hasDerivAt_const (0:ℝ) a)
  simp only [Family.metricPath,one_mul,map_zero,add_zero] at hv
  exact hv.unique (time_matrix H a)

theorem time_level (H : G.Valid (t,x)) (P : Periods X p) (s : ℝ) :
    ((G.family.expand G.e P s).differential G.e t).level 1 0 x = G.time (t,x) := by
  have hu := Family.level_time (G:=G.family.expand G.e P s) (t:=t) (x:=x)
    (H.depth.add contDiffAt_const) G.e 1
  simp only [Family.levelPath,one_mul] at hu
  exact hu.unique ((rate_time H.depth).add_const s)

theorem penalty_eq (H : G.Valid (t,x)) (P : Periods X p) (s ε : ℝ) :
    penalty ((G.family.expand G.e P s).differential G.e t) ε
      (fun y => G.h (t,y)+s) x =
    Paper.Barrier.slope ε (G.h (t,x)+s) * G.time (t,x) := by
  rw [penalty,time_level H]

end Model

end Bochner
end Paper
end
