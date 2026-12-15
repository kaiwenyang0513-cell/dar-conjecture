module

public import Paper.SmoothForms
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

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

/-! ## Smooth dependence of pullback in alternating multilinear maps -/

abbrev firstSlot (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (p : ℕ) :
    Form X (p+1) →L[ℝ] X →L[ℝ] Form X p :=
  (curryLeftLI (𝕜:=ℝ) (E:=X) (F:=ℝ) (n:=p)).toContinuousLinearMap

theorem smooth_of_linear [FiniteDimensional ℝ Y] {L : Z →L[ℝ] Y} (hi : Function.Injective L)
    {f : X → Z} (h : ContDiff ℝ ∞ (L ∘ f)) : ContDiff ℝ ∞ f := by
  obtain ⟨M,hM⟩ := L.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  have he : f = M.toContinuousLinearMap ∘ (L ∘ f) :=
    funext fun x => (LinearMap.congr_fun hM (f x)).symm
  rw [he]
  exact M.toContinuousLinearMap.contDiff.comp h

theorem curry_comp (a : Form Y (p+1)) (T : Z →L[ℝ] Y) (z : Z) :
    firstSlot Z p (a.compContinuousLinearMap T) z =
      (firstSlot Y p a (T z)).compContinuousLinearMap T := by
  ext v
  change a (T ∘ Matrix.vecCons z v) = a (Matrix.vecCons (T z) (T ∘ v))
  congr 1
  funext i
  cases i using Fin.cases <;> rfl

theorem smooth_comp [FiniteDimensional ℝ Z] {a : X → Form Y p} {T : X → Z →L[ℝ] Y}
    (ha : ContDiff ℝ ∞ a) (ht : ContDiff ℝ ∞ T) :
    ContDiff ℝ ∞ (fun x => (a x).compContinuousLinearMap (T x)) := by
  induction p with
  | zero =>
    have he : (fun x => (a x).compContinuousLinearMap (T x)) =
        (compContinuousLinearMapCLM (ι:=Fin 0) (0 : Z →L[ℝ] Y) (F:=ℝ)) ∘ a := by
      funext x
      ext v
      change a x (T x ∘ v) = a x ((0 : Z →L[ℝ] Y) ∘ v)
      exact congrArg (a x) (Subsingleton.elim _ _)
    rw [he]
    exact ContinuousLinearMap.contDiff _ |>.comp ha
  | succ p ih =>
    have hi : Function.Injective (firstSlot Z p) := (curryLeftLI (𝕜:=ℝ) (E:=Z) (F:=ℝ) (n:=p)).injective
    refine smooth_of_linear (Y:=Z →L[ℝ] Form Z p) (L:=firstSlot Z p) (f:=fun x => (a x).compContinuousLinearMap (T x)) hi ?_
    apply contDiff_clm_apply_iff.mpr
    intro z
    simp only [Function.comp_apply,curry_comp]
    exact ih (a:=fun x => firstSlot Y p (a x) (T x z))
      (((firstSlot Y p).contDiff.comp ha).clm_apply (ht.clm_apply contDiff_const))

end DeRham
end Paper
end
