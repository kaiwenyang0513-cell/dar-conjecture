module

public import Paper.SmoothComposition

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

/-! ## Pullback of closed forms -/

variable [FiniteDimensional ℝ X] {f : X → Y}

def pull (f : X → Y) (hf : ContDiff ℝ ∞ f) : Smooth Y p →ₗ[ℝ] Smooth X p where
  toFun a := ⟨fun x => (a.val (f x)).compContinuousLinearMap (fderiv ℝ f x),
    smooth_comp ((smooth a).comp hf) (hf.fderiv_right (m:=∞) (by simp))⟩
  map_add' a b := by
    apply Subtype.ext
    funext x
    exact (compContinuousLinearMapCLM (fderiv ℝ f x) (F:=ℝ) (ι:=Fin p)).map_add _ _
  map_smul' c a := by
    apply Subtype.ext
    funext x
    exact (compContinuousLinearMapCLM (fderiv ℝ f x) (F:=ℝ) (ι:=Fin p)).map_smul _ _

theorem pull_apply (hf : ContDiff ℝ ∞ f) (a : Smooth Y p) (x : X) :
    (pull f hf a).val x = (a.val (f x)).compContinuousLinearMap (fderiv ℝ f x) := rfl

theorem exterior_pull (hf : ContDiff ℝ ∞ f) (a : Smooth Y p) :
    exterior (pull f hf a) = pull f hf (exterior a) :=
  Subtype.ext (funext fun x => extDeriv_pullback (diff a (f x)) (hf.contDiffAt) (by simp))

theorem ClosedOn.pullback {T : Set Y} {a : Smooth Y p} (h : ClosedOn a T)
    (hf : ContDiff ℝ ∞ f) (hs : MapsTo f S T) : ClosedOn (pull f hf a) S := by
  intro x hx
  rw [exterior_pull,pull_apply,h _ (hs hx)]
  rfl

end DeRham
end Paper
end
