module

public import Paper.BoundaryLimit
public import Paper.InverseRates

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

/-! ## Geometric data in space and time -/

structure Model (X I : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [LinearOrder I] [Fintype I] where
  e : Basis I ℝ X
  h : ℝ × X → ℝ
  mass : ℝ × X → ℝ
  jet : ℝ × X → Jet I

namespace Model
open MeasureTheory Minimum Jet
variable {t s ε : ℝ} {K U : Set X} {L : Set ℝ} {F : Field X I}

variable (G : Model X I)

def co (z : ℝ × X) := (G.jet z).B
def curvature (z : ℝ × X) := (G.jet z).A
def conn (i : I) (z : ℝ × X) := (G.jet z).Γ i
def grad (z : ℝ × X) (i : I) := part (0,G.e i) G.h z
def time (z : ℝ × X) := part (1,0) G.h z
def normal (z : ℝ × X) := G.co z *ᵥ G.grad z
def matrix (z : ℝ × X) : Op I := G.mass z • rep (G.co z)
def family : Family X I := ⟨G.h,G.matrix,fun _ => ∅⟩

def field (t s ε : ℝ) : Field X I where
  e := G.e
  jet x := G.jet (t,x)
  weight x := Paper.Barrier.density ε (G.h (t,x)+s) * G.mass (t,x)
  drift x := Paper.Barrier.slope ε (G.h (t,x)+s) • G.grad (t,x)

structure Valid (z : ℝ × X) : Prop where
  depth : ContDiffAt ℝ ∞ G.h z
  mass : ContDiffAt ℝ ∞ G.mass z
  pos : 0 < G.mass z
  inverse : ContDiffAt ℝ ∞ G.co z
  pd : (G.co z).PosDef
  speed : ContDiffAt ℝ ∞ G.curvature z
  coefficients : ∀ i, ContDiffAt ℝ ∞ (G.conn i) z
  spatial : ∀ i, part (0,G.e i) G.co z = (G.jet z).db i
  spatialMass : ∀ i, part (0,G.e i) G.mass z = G.mass z * (G.jet z).density i
  time : part (1,0) G.co z = -(G.co z * G.curvature z * G.co z)
  timeMass : part (1,0) G.mass z = G.mass z * (G.co z * G.curvature z).trace
  gauss : ∀ i j, part (0,G.e i) (G.conn j) z - part (0,G.e j) (G.conn i) z +
    G.conn i z * G.conn j z - G.conn j z * G.conn i z = Bochner.gauss (G.curvature z) i j
  convex : ∃ C : Matrix I I ℝ, C.PosSemidef ∧ ∀ i j,
    (part (0,G.e i) G.normal z + G.conn i z *ᵥ G.normal z) j =
      -(G.co z * C) j i - G.time z * (1 : Matrix I I ℝ) j i

variable {G} {z : ℝ × X}

theorem Valid.grad (H : G.Valid z) : ContDiffAt ℝ ∞ G.grad z :=
  contDiffAt_pi.mpr fun i => part_smooth H.depth (0,G.e i)

theorem Valid.normal (H : G.Valid z) : ContDiffAt ℝ ∞ G.normal z := by
  apply contDiffAt_pi.mpr
  intro i
  exact ContDiffAt.sum fun j _ => (matrix_entry H.inverse i j).mul (contDiffAt_pi.mp H.grad j)

theorem Valid.matrix (H : G.Valid z) : ContDiffAt ℝ ∞ G.matrix z :=
  H.mass.smul (rep_smooth (matrix_entry H.inverse))

theorem Valid.positive (H : G.Valid z) (a : Total I) (ha : a ≠ 0) :
    0 < a ⬝ᵥ G.matrix z a := by
  rw [Model.matrix,_root_.smul_apply,dotProduct_smul,smul_eq_mul]
  exact mul_pos H.pos (rep_pos H.pd ha)

theorem smooth_space {g : ℝ × X → Y} (h : ContDiffAt ℝ ∞ g (t,x)) :
    ContDiffAt ℝ ∞ (fun y => g (t,y)) x :=
  h.comp x (contDiffAt_const.prodMk contDiffAt_id)

theorem rate_space {g : ℝ × X → Y} (h : ContDiffAt ℝ ∞ g (t,x)) (v : X) :
    Rate x v (fun y => g (t,y)) (part (0,v) g (t,x)) := by
  refine ⟨smooth_space h,?_⟩
  simpa only [Prod.mk_add_mk,Prod.smul_mk,smul_zero,add_zero] using (rate h (0,v)).along

theorem rate_time {g : ℝ × X → Y} (h : ContDiffAt ℝ ∞ g (t,x)) :
    HasDerivAt (fun s : ℝ => g (t+s,x)) (part (1,0) g (t,x)) 0 := by
  simpa only [Prod.mk_add_mk,Prod.smul_mk,smul_zero,add_zero,smul_eq_mul,mul_one]
    using (rate h (1,0)).along

end Model

end Bochner
end Paper
end
