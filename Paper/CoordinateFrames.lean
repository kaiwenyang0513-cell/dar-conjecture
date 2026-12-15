module

public import Paper.MovingSurface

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

namespace Surface
open scoped RealInnerProductSpace MovingFrame
variable {z : ℝ × X} {a b : Option I} {t : ℝ} {K : Set X} {L : Set ℝ}
variable {S : Surface X Y I}

/-! ## Symmetry of the differentiated frame columns -/

namespace Regular

theorem dU (h : S.Regular z) (v : ℝ × X) (a b : Option I) :
    part v S.U z a b = ⟪S.b a, part v.2 (S.column b) z.2⟫ := by
  have hd : Rate z v (fun y => S.column b y.2) (part v.2 (S.column b) z.2) :=
    ⟨(h.column_smooth b).comp z (f:=Prod.snd) contDiffAt_snd,
      (rate (h.column_smooth b) v.2).along⟩
  exact ((rate h.normal_smooth v).entry a b).along.unique
    (hd.linear (innerSL ℝ (S.b a))).along

theorem dD (h : S.Regular z) (v : ℝ × X) (a b : Option I) :
    part v S.D z a b = ⟪S.b a, part v (S.vel b) z⟫ :=
  ((rate h.position_smooth v).entry a b).along.unique
    ((rate (h.vel_smooth b) v).linear (innerSL ℝ (S.b a))).along

theorem fixed (h : S.Regular z) :
    part (S.frame.dir none) S.frame.U z = 0 := by
  change part (1,0) S.U z = 0
  ext a b
  rw [h.dU]
  simp [part]

theorem radial (h : S.Regular z) (i : I) (a : Option I) :
    part (S.frame.dir (some i)) S.frame.U z a none = S.frame.U z a (some i) :=
  h.dU (0,S.e i) a none

theorem commute (h : S.Regular z) (i j : I) (a : Option I) :
    part (S.frame.dir (some i)) S.frame.U z a (some j) =
      part (S.frame.dir (some j)) S.frame.U z a (some i) := by
  change part (0,S.e i) S.U z a (some j) = part (0,S.e j) S.U z a (some i)
  rw [h.dU,h.dU]
  exact congrArg (inner ℝ (S.b a)) (parts_commute h.normal (S.e i) (S.e j))

theorem acceleration (h : S.Regular z) (a : Option I) :
    part (S.frame.dir none) S.frame.D z a none = 0 :=
  (h.dD (1,0) a none).trans (by rw [h.affine,inner_zero_right])

theorem holonomic (h : S.Regular z) (i j a : Option I) :
    part (S.frame.dir i) S.frame.D z a j = part (S.frame.dir j) S.frame.D z a i := by
  rw [dir_eq,dir_eq]
  change part _ S.D z a j = part _ S.D z a i
  rw [h.dD,h.dD]
  exact congrArg (inner ℝ (S.b a)) (parts_commute h.position (S.dir i) (S.dir j))

end Regular

end Surface

end Bochner
end Paper
end
