module

public import Paper.HomotopyBound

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

/-! ## The straight-line Poincaré homotopy -/

def line (a : X) (u : X × ℝ) := a + u.2 • (u.1-a)

theorem line_smooth (a : X) : ContDiff ℝ ∞ (line a) :=
  contDiff_const.add (contDiff_snd.smul (contDiff_fst.sub contDiff_const))

theorem line_end (a : X) : (fun x => line a (x,1)) = id := by
  ext x
  simp [line]

theorem line_start (a : X) : (fun x => line a (x,0)) = fun _ => a := by
  ext x
  simp [line]

variable [FiniteDimensional ℝ X]

def contract (a : X) : Smooth X (p+1) →ₗ[ℝ] Smooth X p := transit (line a) (line_smooth a)

theorem poincare (a : X) (f : Smooth X (p+1)) :
    f = contract a (exterior f) + exterior (contract a f) := by
  apply Subtype.ext
  funext x
  have h := homotopy (line_smooth a) f x
  rw [line_end,line_start,congrFun (line_end a) x,congrFun (line_start a) x,
    fderiv_id,fderiv_const_apply] at h
  refine Eq.trans ?_ h
  ext v
  rw [ContinuousAlternatingMap.sub_apply,compContinuousLinearMap_apply,compContinuousLinearMap_apply]
  change f.val x v = f.val x v - f.val a 0
  rw [(f.val a).map_zero,sub_zero]

theorem poincare_zero (a : X) (f : Smooth X 0) :
    f - (f.val a) 0 • one X = contract a (exterior f) := by
  apply Subtype.ext
  funext x
  have h := homotopy_zero (line_smooth a) f x
  rw [line_end,line_start,congrFun (line_end a) x,congrFun (line_start a) x,
    fderiv_id,fderiv_const_apply] at h
  refine Eq.trans ?_ h
  ext v
  change f.val x v - f.val a 0 * 1 = f.val x v - f.val a 0
  rw [mul_one]

end DeRham
end Paper
end
