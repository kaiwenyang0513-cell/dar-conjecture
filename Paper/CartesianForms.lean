module

public import Paper.SmoothForms
public import Paper.ParameterIntegral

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

/-! ## Splitting a form on a cylinder into its space and time parts -/

def space (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (p : ℕ) :
    Form (X × ℝ) p →L[ℝ] Form X p :=
  compContinuousLinearMapCLM (ContinuousLinearMap.inl ℝ X ℝ)

def time (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (p : ℕ) :
    Form (X × ℝ) (p+1) →L[ℝ] Form X p :=
  (space X p).comp ((ContinuousLinearMap.apply ℝ (Form (X × ℝ) p) ((0:X),(1:ℝ))).comp
    (curryLeftLI (𝕜:=ℝ) (E:=X × ℝ) (F:=ℝ) (n:=p)).toContinuousLinearMap)

def part (f : Smooth (X × ℝ) (p+1)) (t : ℝ) (x : X) : Form X p := time X p (f.val (x,t))

theorem time_smooth (f : Smooth (X × ℝ) (p+1)) :
    ContDiff ℝ ∞ (fun z => time X p (f.val z)) :=
  (time X p).contDiff.comp (smooth f)

theorem time_deriv (f : Smooth (X × ℝ) (p+1)) (x : X) (t : ℝ) :
    fderiv ℝ (part f t) x =
      (time X p).comp (firstD f.val (x,t)) :=
  ((time X p).hasFDerivAt.comp x (firstD_has (smooth f) x t)).fderiv

theorem space_deriv (f : Smooth (X × ℝ) p) (x : X) (t : ℝ) :
    HasDerivAt (fun s : ℝ => space X p (f.val (x,s)))
      (space X p (fderiv ℝ f.val (x,t) (0,1))) t := by
  have he : HasFDerivAt (fun s : ℝ => (x,s)) (ContinuousLinearMap.inr ℝ X ℝ) t :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  exact ((space X p).hasFDerivAt.comp t
    ((diff f _).hasFDerivAt.comp t he)).hasDerivAt

end DeRham
end Paper
end
