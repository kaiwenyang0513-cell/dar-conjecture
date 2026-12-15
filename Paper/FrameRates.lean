module

public import Paper.FrameBlocks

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

/-! ## Derivative rules for contraction with a moving frame -/

namespace Rate

omit [LinearOrder I] [LinearOrder J] in
theorem transpose {M : X → Matrix I J ℝ} {B : Matrix I J ℝ}
    (h : Rate x v M B) : Rate x v (fun y => (M y)ᵀ) Bᵀ :=
  Rate.matrix fun i j => h.entry j i

omit [LinearOrder I] [LinearOrder J] in
theorem matvec {M : X → Matrix I J ℝ} {B : Matrix I J ℝ}
    {a : X → J → ℝ} {b : J → ℝ} (h : Rate x v M B) (g : Rate x v a b) :
    Rate x v (fun y => M y *ᵥ a y) (B *ᵥ a x + M x *ᵥ b) := by
  apply Rate.pi
  intro i
  have he := Rate.sum fun j => (h.entry i j).mul (g.eval j)
  rw [Finset.sum_add_distrib] at he
  exact he

end Rate
namespace MovingFrame

variable {V : X → Matrix (Option I) (Option I) ℝ} {L : Matrix (Option I) (Option I) ℝ}

omit [LinearOrder I] in
theorem rate_block (h : Rate x v V L) : Rate x v (fun y => tangential (V y)) (tangential L) :=
  Rate.matrix fun i j => h.entry (some i) (some j)

theorem logarithmic (h : ContDiffAt ℝ ∞ V x) (hu : IsUnit (V x)) (v : X) :
    Rate x v V (V x * ((V x)⁻¹ * part v V x)) := by
  rw [← Matrix.mul_assoc,unit_right hu,Matrix.one_mul]
  exact rate h v

theorem mixed_rate (h : ContDiffAt ℝ ∞ V x) (hu : IsUnit (V x)) (v w : X) :
    part v (fun y => (V y)⁻¹ * part w V y) x =
      -(((V x)⁻¹ * part v V x) * ((V x)⁻¹ * part w V x)) +
        (V x)⁻¹ * part v (part w V) x := by
  rw [(((rate h v).inverse hu).matmul (rate (part_smooth h w) v)).eq,
    Matrix.neg_mul,Matrix.mul_assoc ((V x)⁻¹ * part v V x)]

theorem curvature_identity (h : ContDiffAt ℝ ∞ V x) (hu : IsUnit (V x)) (v w : X) :
    part v (fun y => (V y)⁻¹ * part w V y) x - part w (fun y => (V y)⁻¹ * part v V y) x =
      ((V x)⁻¹ * part w V x) * ((V x)⁻¹ * part v V x) -
        ((V x)⁻¹ * part v V x) * ((V x)⁻¹ * part w V x) := by
  rw [mixed_rate h hu,mixed_rate h hu,parts_commute h v w]
  abel

end MovingFrame

end Bochner
end Paper
end
