module

public import Paper.FrameConnections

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

namespace MovingFrame
variable {z : ℝ × X} {a b : Option I} {M N : Matrix (Option I) (Option I) ℝ}
variable {G : MovingFrame X I}

/-! ## The dual connections and the derivative of the metric -/

theorem Regular.left (h : G.Regular z) : G.B z * G.metric z = 1 :=
  unit_left h.positive.isUnit

theorem Regular.right (h : G.Regular z) : G.metric z * G.B z = 1 :=
  unit_right h.positive.isUnit

theorem Regular.symmetric (h : G.Regular z) : (G.B z)ᵀ = G.B z :=
  h.positive.inv.isHermitian.isSymm.eq

theorem Good.derivative_symm (g : G.Good z) (a : Option I) :
    (part (G.dir a) G.metric z)ᵀ = part (G.dir a) G.metric z := by
  have he : G.metric =ᶠ[𝓝 z] fun x => (G.metric x)ᵀ :=
    g.mono fun x h => h.positive.isHermitian.isSymm.eq.symm
  exact ((rate g.here.R (G.dir a)).transpose.congr he).eq.symm

theorem Regular.T_time (h : G.Regular z) :
    tangential (G.T none z) = G.B z * G.A z := by
  rw [A,h.metric_rate,h.time_H,show tangential (0 : Matrix (Option I) (Option I) ℝ) = 0 from rfl,
    transpose_zero,Matrix.zero_mul,zero_add,← Matrix.mul_assoc,h.left,Matrix.one_mul]

theorem Good.T_corner (g : G.Good z) (i : I) : G.T (some i) z none none = 0 := by
  have hg := (g.here.pair (some i)).entry none none
  have he : (fun _ => (1:ℝ)) =ᶠ[𝓝 z] fun y => ((G.U y)ᵀ * G.D y) none none :=
    g.mono fun _ h => by simp only [h.duality,diag_zero]
  have hh := (hg.congr he).along.unique (hasDerivAt_const _ _)
  rw [Matrix.add_apply,diag_right,Matrix.transpose_apply,g.here.H_column,
    diag_left,Matrix.one_apply_ne (by simp),zero_add] at hh
  exact hh

theorem Good.volume_space (g : G.Good z) (i : I) :
    part (G.dir (some i)) G.mass z = G.mass z * (G.Ξ i z).trace := by
  rw [(g.here.mass_rate _).eq,frame_trace,g.T_corner,zero_add,Ξ]

theorem Regular.volume_time (h : G.Regular z) :
    part (G.dir none) G.mass z = G.mass z * (G.B z * G.A z).trace := by
  rw [(h.mass_rate _).eq,frame_trace,h.time_T,zero_add,h.T_time]

theorem Regular.spatial_B (h : G.Regular z) (i : I) :
    part (G.dir (some i)) G.B z = -(G.Ξ i z * G.B z + G.B z * (G.Γ i z)ᵀ) := by
  have ht := ((rate h.R (G.dir (some i))).inverse h.positive.isUnit).eq
  change part _ G.B z = -(G.B z * part _ G.metric z * G.B z) at ht
  rw [ht,h.metric_rate,Matrix.mul_add,Matrix.add_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (G.metric z),h.right,Matrix.mul_one,
    ← Matrix.mul_assoc _ (G.metric z),h.left,Matrix.one_mul,add_comm]
  rfl

theorem Good.self_adjoint (g : G.Good z) (i : I) :
    G.Δ i z * G.B z = G.B z * (G.Δ i z)ᵀ := by
  have h := g.here
  have he : G.B =ᶠ[𝓝 z] fun y => (G.B y)ᵀ := g.mono fun _ hy => hy.symmetric.symm
  have ht := ((rate h.inverse (G.dir (some i))).transpose.congr he).eq
  rw [h.spatial_B,transpose_neg,transpose_add,transpose_mul,transpose_mul,
    transpose_transpose,h.symmetric,neg_inj] at ht
  rw [Δ,Matrix.sub_mul,transpose_sub,Matrix.mul_sub]
  exact sub_eq_sub_iff_add_eq_add.mpr ht

end MovingFrame

end Bochner
end Paper
end
