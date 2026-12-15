module

public import Paper.GradientLimit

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

open Equality Sections.Windows
namespace Sweep
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {K L D : Set Y} {a b c d s t r T M : ℝ} {u v w x y z : Y}
    {P Z : ℕ → Set Y} {q : ℕ → Y} {τ : ℕ → ℝ}

/-! ## Regularity of the inverse parametrizations -/

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {f : E → F} {g : F → E} {e : E} {m : WithTop ℕ∞}

theorem inverse_local (h : ContDiffAt ℝ m f e) (hm : m ≠ 0)
    (hi : Function.Injective (fderiv ℝ f e)) (hr : finrank ℝ E = finrank ℝ F)
    (hg : ∀ᶠ w in 𝓝 e, g (f w) = w) :
    ContDiffAt ℝ m g (f e) ∧ Filter.map f (𝓝 e) = 𝓝 (f e) := by
  let A := (LinearEquiv.ofInjectiveOfFinrankEq (fderiv ℝ f e).toLinearMap hi hr).toContinuousLinearEquiv
  have hs : HasStrictFDerivAt f (A : E →L[ℝ] F) e := h.hasStrictFDerivAt hm
  refine ⟨(h.to_localInverse hs.hasFDerivAt hm).congr_of_eventuallyEq ?_,
    hs.map_nhds_eq_of_equiv⟩
  exact hs.localInverse_unique hg

end Sweep
end Paper
end
