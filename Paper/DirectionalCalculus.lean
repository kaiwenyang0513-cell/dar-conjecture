module

public import Paper.BochnerBound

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

/-! ## Smooth data with a specified derivative in a chart -/

def part (v : X) (f : X → Y) (x : X) := fderiv ℝ f x v

structure Rate (x v : X) (f : X → Y) (u : Y) : Prop where
  smooth : ContDiffAt ℝ ∞ f x
  along : HasDerivAt (fun t : ℝ => f (x+t • v)) u 0

theorem rate (h : ContDiffAt ℝ ∞ f x) (v : X) : Rate x v f (part v f x) :=
  ⟨h,(h.differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt v⟩

theorem part_smooth (h : ContDiffAt ℝ ∞ f x) (v : X) :
    ContDiffAt ℝ ∞ (part v f) x :=
  (h.fderiv_right (by simp)).clm_apply contDiffAt_const

theorem parts_commute (h : ContDiffAt ℝ ∞ f x) (v z : X) :
    part v (part z f) x = part z (part v f) x := by
  have h₂ := (h.fderiv_right (m:=1) (by simp)).differentiableAt one_ne_zero
  unfold part
  rw [fderiv_clm_apply h₂ (differentiableAt_const _),fderiv_clm_apply h₂ (differentiableAt_const _)]
  simp only [fderiv_const_apply,ContinuousLinearMap.comp_zero,zero_add]
  exact h.isSymmSndFDerivAt (by simp) v z

namespace Rate

theorem eq (h : Rate x v f u) : part v f x = u := (rate h.smooth v).along.unique h.along

theorem const (c : Y) : Rate x v (fun _ => c) 0 := ⟨contDiffAt_const,hasDerivAt_const _ _⟩

theorem add (h : Rate x v f u) (k : Rate x v g w) :
    Rate x v (fun y => f y + g y) (u+w) := ⟨h.smooth.add k.smooth,h.along.add k.along⟩

theorem sub (h : Rate x v f u) (k : Rate x v g w) :
    Rate x v (fun y => f y - g y) (u-w) := ⟨h.smooth.sub k.smooth,h.along.sub k.along⟩

theorem linear (h : Rate x v f u) (T : Y →L[ℝ] Z) :
    Rate x v (fun y => T (f y)) (T u) :=
  ⟨T.contDiff.contDiffAt.comp _ h.smooth,T.hasFDerivAt.comp_hasDerivAt 0 h.along⟩

theorem apply {L : X → Y →L[ℝ] Z} {T : Y →L[ℝ] Z}
    (h : Rate x v L T) (k : Rate x v f u) :
    Rate x v (fun y => L y (f y)) (T (f x) + L x u) := by
  refine ⟨h.smooth.clm_apply k.smooth,?_⟩
  simpa only [zero_smul,add_zero] using h.along.clm_apply k.along

theorem smul (h : Rate x v c r) (k : Rate x v f u) :
    Rate x v (fun y => c y • f y) (c x • u + r • f x) := by
  refine ⟨h.smooth.smul k.smooth,?_⟩
  simpa only [zero_smul,add_zero] using! h.along.smul k.along

theorem mul {d : X → ℝ} {s : ℝ} (h : Rate x v c r) (k : Rate x v d s) :
    Rate x v (fun y => c y * d y) (r * d x + c x * s) := by
  refine ⟨h.smooth.mul k.smooth,?_⟩
  simpa only [zero_smul,add_zero] using! h.along.mul k.along

omit [LinearOrder I] in
theorem sum {f : I → X → Y} {u : I → Y}
    (h : ∀ i, Rate x v (f i) (u i)) :
    Rate x v (fun y => ∑ i, f i y) (∑ i, u i) :=
  ⟨ContDiffAt.sum fun i _ => (h i).smooth,HasDerivAt.fun_sum fun i _ => (h i).along⟩

omit [LinearOrder I] in
theorem pi {f : X → I → Y} {u : I → Y}
    (h : ∀ i, Rate x v (fun y => f y i) (u i)) : Rate x v f u :=
  ⟨contDiffAt_pi.mpr fun i => (h i).smooth,hasDerivAt_pi.mpr fun i => (h i).along⟩

omit [LinearOrder I] in
theorem eval {f : X → I → Y} {u : I → Y}
    (h : Rate x v f u) (i) : Rate x v (fun y => f y i) (u i) :=
  ⟨contDiffAt_pi.mp h.smooth i,hasDerivAt_pi.mp h.along i⟩

omit [LinearOrder I] [LinearOrder J] in
theorem entry {M : X → Matrix I J ℝ} {D : Matrix I J ℝ}
    (h : Rate x v M D) (i j) : Rate x v (fun y => M y i j) (D i j) :=
  h.linear (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

omit [LinearOrder I] [LinearOrder J] in
theorem matrix {M : X → Matrix I J ℝ} {D : Matrix I J ℝ}
    (h : ∀ i j, Rate x v (fun y => M y i j) (D i j)) : Rate x v M D := by
  have hu : Rate x v (fun y i j => M y i j) (fun i j => D i j) := pi fun i => pi (h i)
  exact hu.linear (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap

end Rate

end Bochner
end Paper
end
