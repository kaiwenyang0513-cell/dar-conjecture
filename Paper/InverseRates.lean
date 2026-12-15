module

public import Paper.VolumeRate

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

/-! ## Differentiating a map of invertible matrices -/

variable {M N : X → Matrix I I ℝ}

omit [LinearOrder I] [LinearOrder J] in
theorem smooth_matrix {L : X → Matrix I J ℝ}
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun x => L x i j) x) :
    ContDiffAt ℝ ∞ L x := by
  have hu : ContDiffAt ℝ ∞ (fun y i j => L y i j) x :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr (h i)
  exact (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap.contDiff.contDiffAt.comp x hu

omit [LinearOrder I] [LinearOrder J] in
theorem matrix_entry {L : X → Matrix I J ℝ} (h : ContDiffAt ℝ ∞ L x) (i : I) (j : J) :
    ContDiffAt ℝ ∞ (fun y => L y i j) x := ((rate h 0).entry i j).smooth

theorem near_unit (h : ContDiffAt ℝ ∞ M x) (hu : IsUnit (M x)) :
    ∀ᶠ y in 𝓝 x, IsUnit (M y) := by
  have hn : (M x).det ≠ 0 := ((isUnit_iff_isUnit_det _).mp hu).ne_zero
  filter_upwards [(det_smooth (matrix_entry h)).continuousAt.eventually
    (eventually_ne_nhds hn)] with y hy
  exact (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hy)

theorem inverse_smooth (h : ContDiffAt ℝ ∞ M x) (hu : IsUnit (M x)) :
    ContDiffAt ℝ ∞ (fun y => (M y)⁻¹) x := by
  have hn : (M x).det ≠ 0 := ((isUnit_iff_isUnit_det _).mp hu).ne_zero
  have hd := (det_smooth (matrix_entry h)).inv hn
  apply smooth_matrix
  intro i j
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,Matrix.adjugate_apply]
  apply hd.mul
  apply det_smooth
  intro k l
  by_cases hk : k = j
  · subst k
    simp only [Matrix.updateRow_self]
    exact contDiffAt_const
  simp only [Matrix.updateRow_ne hk]
  exact matrix_entry h _ _

namespace Rate

theorem congr {f g : X → Y} (h : Rate x v f u) (he : g =ᶠ[𝓝 x] f) :
    Rate x v g u := by
  have hh : part v g x = u := by rw [part,he.fderiv_eq];exact h.eq
  rw [← hh]
  exact rate (h.smooth.congr_of_eventuallyEq he) _

theorem matmul (h : Rate x v M A) (g : Rate x v N B) :
    Rate x v (fun y => M y * N y) (A * N x + M x * B) :=
  ⟨h.smooth.mul g.smooth,by simpa only [zero_smul,add_zero] using! h.along.mul g.along⟩

theorem inverse (h : Rate x v M A) (hu : IsUnit (M x)) :
    Rate x v (fun y => (M y)⁻¹) (-((M x)⁻¹ * A * (M x)⁻¹)) := by
  have hi := rate (inverse_smooth h.smooth hu) v
  have he : (fun _ : X => (1:Matrix I I ℝ)) =ᶠ[𝓝 x] fun y => M y * (M y)⁻¹ :=
    (near_unit h.smooth hu).mono fun _ hy => (unit_right hy).symm
  have hh := ((h.matmul hi).congr he).along.unique (Rate.const (x:=x) (v:=v) 1).along
  have hr := congrArg ((M x)⁻¹ * ·) hh
  simp only [Matrix.mul_add,← Matrix.mul_assoc,unit_left hu,Matrix.one_mul,Matrix.mul_zero] at hr
  rwa [← eq_neg_of_add_eq_zero_right hr]

theorem abs_log {q : ℝ} (h : Rate x v c (c x * q)) (hc : c x ≠ 0) :
    Rate x v (fun y => |c y|) (|c x| * q) := by
  rcases hc.lt_or_gt with hh|hh
  · rw [abs_of_neg hh,neg_mul]
    have hg : Rate x v (fun y => -c y) (-(c x*q)) := ⟨h.smooth.neg,h.along.neg⟩
    exact hg.congr ((h.smooth.continuousAt.eventually (gt_mem_nhds hh)).mono fun _ he => abs_of_neg he)
  rw [abs_of_pos hh]
  exact h.congr ((h.smooth.continuousAt.eventually (lt_mem_nhds hh)).mono fun _ he => abs_of_pos he)

end Rate

end Bochner
end Paper
end
