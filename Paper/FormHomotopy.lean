module

public import Paper.TimeIntegral
public import Paper.SmoothPullback

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace DeRham
open ContinuousAlternatingMap
open scoped ContDiff
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {p k : ℕ} {S U : Set X} {x y z : X}

/-! ## The homotopy identity including degree zero -/

def velocity (f : Smooth (X × ℝ) p) (x : X) (t : ℝ) :=
  space X p (fderiv ℝ f.val (x,t) (0,1))

theorem velocity_cont (f : Smooth (X × ℝ) p) (x : X) : Continuous (velocity f x) :=
  (space X p).continuous.comp ((((smooth f).continuous_fderiv (by simp)).comp
    (continuous_const.prodMk continuous_id)).clm_apply continuous_const)

theorem fundamental (f : Smooth (X × ℝ) p) (x : X) :
    (∫ t in Icc (0:ℝ) 1, velocity f x t) =
      space X p (f.val (x,1)) - space X p (f.val (x,0)) := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => space_deriv f x t) ((velocity_cont f x).intervalIntegrable 0 1)

variable [FiniteDimensional ℝ X]

theorem cylinder_int (f : Smooth (X × ℝ) (p+1)) (x : X) :
    space X (p+1) (f.val (x,1)) - space X (p+1) (f.val (x,0)) =
      (primitive (exterior f)).val x + (exterior (primitive f)).val x := by
  rw [← fundamental,exterior_integral]
  change _ = (∫ t in Icc (0:ℝ) 1, part (exterior f) t x) + _
  rw [← integral_add (part_int (exterior f) x)
    ((part_exterior_cont f x).continuousOn.integrableOn_compact isCompact_Icc)]
  apply integral_congr_ae
  filter_upwards with t
  rw [part,cylinder,sub_add_cancel]
  rfl

theorem cylinder_int_zero (f : Smooth (X × ℝ) 0) (x : X) :
    space X 0 (f.val (x,1)) - space X 0 (f.val (x,0)) =
      (primitive (exterior f)).val x := by
  rw [← fundamental]
  change _ = (∫ t in Icc (0:ℝ) 1, part (exterior f) t x)
  apply integral_congr_ae
  filter_upwards with t
  exact (cylinder_zero f x t).symm

variable {F : X × ℝ → Y}

theorem space_pull (hf : ContDiff ℝ ∞ F) (a : Smooth Y p) (x : X) (t : ℝ) :
    space X p ((pull F hf a).val (x,t)) =
      (a.val (F (x,t))).compContinuousLinearMap (fderiv ℝ (fun z => F (z,t)) x) := by
  have hh : HasFDerivAt (fun y : X => (y,t)) (ContinuousLinearMap.inl ℝ X ℝ) x :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  have he : HasFDerivAt (fun y => F (y,t))
      ((fderiv ℝ F (x,t)).comp (ContinuousLinearMap.inl ℝ X ℝ)) x :=
    ((hf.differentiable (by simp)) _).hasFDerivAt.comp x hh
  rw [he.fderiv]
  rfl

def transit (F : X × ℝ → Y) (hf : ContDiff ℝ ∞ F) :
    Smooth Y (p+1) →ₗ[ℝ] Smooth X p := primitive.comp (pull F hf)

theorem homotopy (hf : ContDiff ℝ ∞ F) (a : Smooth Y (p+1)) (x : X) :
    (a.val (F (x,1))).compContinuousLinearMap (fderiv ℝ (fun z => F (z,1)) x) -
    (a.val (F (x,0))).compContinuousLinearMap (fderiv ℝ (fun z => F (z,0)) x) =
    (transit F hf (exterior a)).val x + (exterior (transit F hf a)).val x := by
  rw [← space_pull hf,← space_pull hf,cylinder_int,exterior_pull]
  rfl

theorem homotopy_zero (hf : ContDiff ℝ ∞ F) (a : Smooth Y 0) (x : X) :
    (a.val (F (x,1))).compContinuousLinearMap (fderiv ℝ (fun z => F (z,1)) x) -
    (a.val (F (x,0))).compContinuousLinearMap (fderiv ℝ (fun z => F (z,0)) x) =
    (transit F hf (exterior a)).val x := by
  rw [← space_pull hf,← space_pull hf,cylinder_int_zero,exterior_pull]
  rfl

end DeRham
end Paper
end
