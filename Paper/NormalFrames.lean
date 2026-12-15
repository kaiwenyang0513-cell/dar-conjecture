module

public import Paper.FrameRates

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
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Matrix.Norms.Operator MatrixOrder
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x v : X} {f g : X → Y} {u w : Y} {c : X → ℝ} {r : ℝ}

/-! ## The rescaled normal frame and the moving position frame

The first column of U is the rescaled normal and the remaining columns are
its derivatives. The first column of D is the velocity, followed by the
spatial derivatives of the position. N is the ambient gradient of the
defining function, with the positive sign on the interior. -/

structure MovingFrame (X I : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [LinearOrder I] [Fintype I] where
  e : Basis I ℝ X
  U : ℝ × X → Matrix (Option I) (Option I) ℝ
  D : ℝ × X → Matrix (Option I) (Option I) ℝ
  h : ℝ × X → ℝ
  N : ℝ × X → Option I → ℝ

namespace MovingFrame
variable {z : ℝ × X} {a b : Option I} {M N : Matrix (Option I) (Option I) ℝ}

variable (G : MovingFrame X I)

def dir : Option I → ℝ × X
  | none => (1,0)
  | some i => (0,G.e i)

def H (a : Option I) (z : ℝ × X) := (G.U z)⁻¹ * part (G.dir a) G.U z
def T (a : Option I) (z : ℝ × X) := (G.D z)⁻¹ * part (G.dir a) G.D z
def metric (z : ℝ × X) := tangential ((G.U z)ᵀ * G.D z)
def A (z : ℝ × X) := part (G.dir none) G.metric z
def B (z : ℝ × X) := (G.metric z)⁻¹
def Γ (i : I) (z : ℝ × X) := tangential (G.H (some i) z)
def Ξ (i : I) (z : ℝ × X) := tangential (G.T (some i) z)
def Δ (i : I) (z : ℝ × X) := G.Ξ i z - G.Γ i z
def mass (z : ℝ × X) := |(G.D z).det|
def grad (z : ℝ × X) (a : Option I) := part (G.dir a) G.h z
def shape (z : ℝ × X) : Matrix I I ℝ := Matrix.of fun j i =>
  -((G.D z)ᵀ *ᵥ part (G.dir (some i)) G.N z) (some j)

structure Regular (z : ℝ × X) : Prop where
  normal : ContDiffAt ℝ ∞ G.U z
  position : ContDiffAt ℝ ∞ G.D z
  depth : ContDiffAt ℝ ∞ G.h z
  gradient : ContDiffAt ℝ ∞ G.N z
  duality : (G.U z)ᵀ * G.D z = diagonal (G.metric z)
  positive : (G.metric z).PosDef
  fixed : part (G.dir none) G.U z = 0
  radial : ∀ i a, part (G.dir (some i)) G.U z a none = G.U z a (some i)
  commute : ∀ i j a, part (G.dir (some i)) G.U z a (some j) =
    part (G.dir (some j)) G.U z a (some i)
  affine : ∀ a, part (G.dir none) G.D z a none = 0
  holonomic : ∀ i j a, part (G.dir i) G.D z a j = part (G.dir j) G.D z a i
  pull : (G.D z)ᵀ *ᵥ G.N z = G.grad z
  convex : (G.shape z).PosSemidef

def Good (z : ℝ × X) := ∀ᶠ w in 𝓝 z, G.Regular w

variable {G : MovingFrame X I}

theorem Good.here (h : G.Good z) : G.Regular z := h.self_of_nhds

theorem Good.near (h : G.Good z) : ∀ᶠ w in 𝓝 z, G.Good w := eventually_eventually_nhds.mpr h

theorem Regular.bases (h : G.Regular z) :
    IsUnit (G.U z) ∧ IsUnit (G.D z) := pair_units h.positive h.duality

theorem Regular.R (h : G.Regular z) : ContDiffAt ℝ ∞ G.metric z :=
  (rate_block ((rate h.normal 0).transpose.matmul (rate h.position 0))).smooth

theorem Regular.inverse (h : G.Regular z) : ContDiffAt ℝ ∞ G.B z :=
  inverse_smooth h.R h.positive.isUnit

theorem Regular.formH (h : G.Regular z) (a : Option I) : ContDiffAt ℝ ∞ (G.H a) z :=
  (inverse_smooth h.normal h.bases.1).mul (part_smooth h.normal _)

theorem Regular.pos (h : G.Regular z) : 0 < G.mass z :=
  abs_pos.mpr ((Matrix.isUnit_iff_isUnit_det _).mp h.bases.2).ne_zero

end MovingFrame

end Bochner
end Paper
end
