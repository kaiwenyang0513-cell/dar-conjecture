module

public import Paper.DirectionalCalculus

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

/-! ## Connection, density and drift in a smooth coordinate chart -/

def gauss (A : Matrix I I ℝ) (i j : I) :=
  vecMulVec (Pi.single i 1) (A j) - vecMulVec (Pi.single j 1) (A i)

theorem gauss_slot (A : Matrix I I ℝ) (i j : I) : -slot (gauss A i j) = curvature A i j := by
  rw [gauss,map_sub,neg_sub,slot_outer,slot_outer,insert_single,insert_single]
  rfl

structure Field (X I : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [LinearOrder I] [Fintype I] where
  e : Basis I ℝ X
  jet : X → Jet I
  weight : X → ℝ
  drift : X → I → ℝ

namespace Field
variable (F : Field X I)

def conn (i : I) (x : X) := (F.jet x).Γ i
def co (x : X) := (F.jet x).B
def vector (x : X) := F.co x *ᵥ F.drift x
def covarVector (x : X) : Matrix I I ℝ := Matrix.of fun j i =>
  (part (F.e i) F.vector x + F.conn i x *ᵥ F.vector x) j

structure Valid (x : X) : Prop where
  pos : (F.co x).PosDef
  positive : 0 < F.weight x
  density : ∀ i, Rate x (F.e i) F.weight (F.weight x*((F.jet x).density i + F.drift x i))
  inverse : ∀ i, Rate x (F.e i) F.co ((F.jet x).db i)
  speed : ContDiffAt ℝ ∞ (fun z => (F.jet z).A) x
  coefficients : ∀ i, ContDiffAt ℝ ∞ (F.conn i) x
  force : ContDiffAt ℝ ∞ F.drift x
  curvature : ∀ i j, part (F.e i) (F.conn j) x - part (F.e j) (F.conn i) x +
      F.conn i x * F.conn j x - F.conn j x * F.conn i x = gauss (F.jet x).A i j

variable {F}

theorem Valid.co (h : F.Valid x) : ContDiffAt ℝ ∞ F.co x := by
  by_cases hn : Nonempty I
  · exact (h.inverse (Classical.choice hn)).smooth
  have : IsEmpty I := not_nonempty_iff.mp hn
  have he : F.co = fun _ => (0:Matrix I I ℝ) := by
    ext y i
    exact isEmptyElim i
  rw [he]
  exact contDiffAt_const

theorem Valid.direction (h : F.Valid x) : ContDiffAt ℝ ∞ F.vector x := by
  rw [contDiffAt_pi]
  intro i
  have he (j : I) : ContDiffAt ℝ ∞ (fun y => F.co y i j) x :=
    ((h.inverse i).entry i j).smooth
  exact ContDiffAt.sum fun j _ => (he j).mul (contDiffAt_pi.mp h.force j)

theorem Valid.logarithm [Nonempty I] (h : F.Valid x) : ContDiffAt ℝ ∞ F.weight x :=
  (h.density (Classical.arbitrary _)).smooth

variable (F)
def nabla (a : X → Total I) (x : X) (i : I) :=
  part (F.e i) a x - slot (F.conn i x) (a x)

def second (a : X → Total I) (x : X) (i j : I) :=
  F.nabla (fun y => F.nabla a y j) x i

def ext (a : X → Total I) (x : X) := Jet.alt fun i => part (F.e i) a x
def trace (a : X → Total I) (x : X) :=
  (F.jet x).weightedTrace (F.drift x) (a x) (F.nabla a x)

theorem exterior (a : X → Total I) (x : X) :
    Jet.alt (F.nabla a x) = F.ext a x := by
  have he := congrArg (fun T : Op I => T (a x)) (F.jet x).conn.wedge_slot
  simp only [_root_.sum_apply,mul_apply_eq_comp] at he
  change _ = (0:Total I) at he
  simp only [Jet.alt,nabla,map_sub,Finset.sum_sub_distrib,conn,he,sub_zero,ext]

end Field

end Bochner
end Paper
end
