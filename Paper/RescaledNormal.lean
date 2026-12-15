module

public import Paper.ContactPath

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

open ConvexVol.Radial Metric SupportSets CutFamily
open scoped ContDiff
open Sections Sections.SmoothBody Matrix Module
open scoped Matrix.Norms.Operator MatrixOrder
namespace NormalChart
variable {X Y I : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [LinearOrder I] [Fintype I]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] {K L D : Set Y} {i j : I} {x v : X}
    {s t r : ℝ} {z : ℝ × X} {u w : Y}
variable {N : NormalChart X Y I}

/-! ## Differentiating the rescaled normal and the support point -/

omit [FiniteDimensional ℝ X]

omit [FiniteDimensional ℝ Y] in
theorem Pair.gap_smooth (H : Pair K L) (N : NormalChart X Y I) :
    ContDiff ℝ ∞ (fun x => gap K L (N.u x)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact ((H.right.smooth _ (N.ne_zero x)).sub (H.left.smooth _ (N.ne_zero x))).comp x
    N.smooth.contDiffAt

omit [FiniteDimensional ℝ Y] in
theorem Pair.normal_smooth (H : Pair K L) (hg : 0 < gap K L (N.u x)) :
    ContDiffAt ℝ ∞ (N.scaled K L) x :=
  ((H.gap_smooth N).contDiffAt.inv hg.ne').smul N.smooth.contDiffAt

theorem Pair.gap_rate (H : Pair K L) (N : NormalChart X Y I) (x v : X) :
    fderiv ℝ (fun y => gap K L (N.u y)) x v =
      ⟪speed K L (N.u x),fderiv ℝ N.u x v⟫ := by
  have hu := N.ne_zero x
  have hD := N.smooth.differentiable (by simp) x
  rw [speed,inner_sub_left,contact_inner,contact_inner]
  let G := fun y => ht L y - ht K y
  change fderiv ℝ (G ∘ N.u) x v = _
  have hh := ((H.right.smooth _ hu).differentiableAt (by simp)).hasFDerivAt.sub
    ((H.left.smooth _ hu).differentiableAt (by simp)).hasFDerivAt
  exact congrArg (fun L : X →L[ℝ] ℝ => L v) (hh.comp x hD.hasFDerivAt).fderiv

theorem Pair.normal_deriv (H : Pair K L) (hg : 0 < gap K L (N.u x)) (v : X) :
    fderiv ℝ (N.scaled K L) x v =
      (gap K L (N.u x))⁻¹ • fderiv ℝ N.u x v +
      (-⟪speed K L (N.u x),fderiv ℝ N.u x v⟫ / gap K L (N.u x)^2) • N.u x := by
  have hg' := ((H.gap_smooth N).differentiable (by simp) x).hasFDerivAt
  have hh := (hasDerivAt_inv hg.ne').comp_hasFDerivAt x hg'
  have ht := hh.smul (N.smooth.differentiable (by simp) x).hasFDerivAt
  simp only [Function.comp_def] at ht
  change fderiv ℝ ((fun x => (gap K L (N.u x))⁻¹) • N.u) x v = _
  rw [ht.fderiv,_root_.add_apply,ContinuousLinearMap.smulRight_apply,_root_.smul_apply,
    _root_.smul_apply,H.gap_rate,smul_eq_mul]
  simp only [div_eq_inv_mul,neg_mul,mul_neg]

theorem Pair.rescaled_speed (H : Pair K L) (hg : 0 < gap K L (N.u x)) :
    ⟪N.scaled K L x,speed K L (N.u x)⟫ = 1 := by
  rw [scaled,real_inner_smul_left,H.speed_pairing (N.ne_zero _),inv_mul_cancel₀ hg.ne']

theorem Pair.speed_normal (H : Pair K L) (hg : 0 < gap K L (N.u x)) (v : X) :
    ⟪fderiv ℝ (N.scaled K L) x v,speed K L (N.u x)⟫ = 0 := by
  rw [H.normal_deriv hg,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    H.speed_pairing (N.ne_zero _),real_inner_comm (speed _ _ _)]
  field_simp
  ring

theorem Pair.spatial (H : Pair K L) (N : NormalChart X Y I) (z : ℝ × X) (v : X) :
    Bochner.part (0,v) (N.position K L) z =
      (1-z.1) • fderiv ℝ (contact K) (N.u z.2) (fderiv ℝ N.u z.2 v) +
        z.1 • fderiv ℝ (contact L) (N.u z.2) (fderiv ℝ N.u z.2 v) := by
  have hc (D : Set Y) (h : SmoothBody D) := ((h.smooth_contact
    (N.ne_zero z.2)).differentiableAt (by simp)).hasFDerivAt.comp z.2
      (N.smooth.differentiable (by simp) _).hasFDerivAt
  have hh := ((hc K H.left).const_smul (1-z.1)).add ((hc L H.right).const_smul z.1)
  have ht := (Bochner.rate (H.position_smooth N).contDiffAt ((0:ℝ),v) (x:=z)).along
  simp only [position,point,Prod.fst_add,Prod.snd_add,Prod.smul_mk,smul_zero,add_zero] at ht
  exact ht.unique (hh.hasLineDerivAt v)

end NormalChart
end Paper
end
