module

public import Paper.ConvexHessian

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Bochner
open Compound
variable {I J : Type*} [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]
    {p : ℕ} {i j k : I}

open DeRham
open scoped ContDiff
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

open scoped Matrix.Norms.Operator MatrixOrder
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x v : X} {f g : X → Y} {u w : Y} {c : X → ℝ} {r : ℝ}

/-! ## A moving parametrized surface and its transverse normal -/

structure Surface (X Y I : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [LinearOrder I] [Fintype I] where
  e : Basis I ℝ X
  b : OrthonormalBasis (Option I) ℝ Y
  y : X → Y
  q : ℝ × X → Y
  f : Y → ℝ

namespace Surface
open scoped RealInnerProductSpace MovingFrame
variable {z : ℝ × X} {a b : Option I} {t : ℝ} {K : Set X} {L : Set ℝ}

variable (S : Surface X Y I)

def dir : Option I → ℝ × X
  | none => (1,0)
  | some i => (0,S.e i)

def column (a : Option I) (x : X) : Y :=
  match a with
  | none => S.y x
  | some i => part (S.e i) S.y x

def vel (a : Option I) := part (S.dir a) S.q
def U (z : ℝ × X) : Matrix (Option I) (Option I) ℝ :=
  Matrix.of fun a b => ⟪S.b a,S.column b z.2⟫
def D (z : ℝ × X) : Matrix (Option I) (Option I) ℝ :=
  Matrix.of fun a b => ⟪S.b a,S.vel b z⟫
def depth (z : ℝ × X) := 1 - S.f (S.q z)
def ambient (z : ℝ × X) (a : Option I) := -part (S.b a) S.f (S.q z)
def frame : MovingFrame X I := ⟨S.e,S.U,S.D,S.depth,S.ambient⟩

def R (z : ℝ × X) : Matrix I I ℝ :=
  Matrix.of fun i j => ⟪S.column (some i) z.2,S.vel (some j) z⟫

structure Regular (z : ℝ × X) : Prop where
  normal : ContDiffAt ℝ ∞ S.y z.2
  position : ContDiffAt ℝ ∞ S.q z
  affine : part (1,0) (S.vel none) z = 0
  speed : ⟪S.y z.2,S.vel none z⟫ = 1
  orthogonal : ∀ i, ⟪S.y z.2,S.vel (some i) z⟫ = 0
  transverse : ∀ i, ⟪S.column (some i) z.2,S.vel none z⟫ = 0
  positive : (S.R z).PosDef
  smooth : ContDiffAt ℝ ∞ S.f (S.q z)
  convex : ConvexOn ℝ univ S.f

theorem dir_eq (a : Option I) : S.frame.dir a = S.dir a := by cases a <;> rfl

theorem entries (z : ℝ × X) (a b : Option I) :
    ((S.U z)ᵀ * S.D z) a b = ⟪S.column a z.2,S.vel b z⟫ := by
  rw [Matrix.mul_apply,← S.b.sum_inner_mul_inner (S.column a z.2)]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (· * ⟪S.b j,S.vel b z⟫) (real_inner_comm _ _)

theorem metric_eq (z : ℝ × X) : S.frame.metric z = S.R z := by
  ext i j
  exact S.entries z _ _

variable {S : Surface X Y I}

theorem Regular.dual (h : S.Regular z) :
    (S.U z)ᵀ * S.D z = MovingFrame.diagonal (S.frame.metric z) := by
  ext a b
  rw [S.entries,S.metric_eq]
  cases a <;> cases b
  · exact h.speed
  · exact h.orthogonal _
  · exact h.transverse _
  rfl

theorem Regular.column_smooth (h : S.Regular z) (a : Option I) :
    ContDiffAt ℝ ∞ (S.column a) z.2 := by
  cases a
  · exact h.normal
  exact part_smooth h.normal _

theorem Regular.vel_smooth (h : S.Regular z) (a : Option I) :
    ContDiffAt ℝ ∞ (S.vel a) z := part_smooth h.position _

theorem Regular.normal_smooth (h : S.Regular z) : ContDiffAt ℝ ∞ S.U z :=
  smooth_matrix fun _ b => ContDiffAt.inner ℝ contDiffAt_const
    ((h.column_smooth b).comp z (f:=Prod.snd) contDiffAt_snd)

theorem Regular.position_smooth (h : S.Regular z) : ContDiffAt ℝ ∞ S.D z :=
  smooth_matrix fun _ b => ContDiffAt.inner ℝ contDiffAt_const (h.vel_smooth b)

theorem Regular.gradient_smooth (h : S.Regular z) : ContDiffAt ℝ ∞ S.ambient z :=
  contDiffAt_pi.mpr fun a => ((part_smooth h.smooth (S.b a)).comp z h.position).neg

end Surface

end Bochner
end Paper
end
