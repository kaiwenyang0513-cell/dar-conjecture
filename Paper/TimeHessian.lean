module

public import Paper.TimeDerivative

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

variable [Nontrivial Y]
open scoped NNReal
namespace Control
variable (h : Control K L T a c M)
include h

/-! ## Positivity of the joint Hessian -/

theorem symmetry (hx : x ∈ region K L T) (hd : DifferentiableAt ℝ (gradient K L) x)
    (v w : Y) :
    ⟪fderiv ℝ (gradient K L) x v,w⟫ = ⟪fderiv ℝ (gradient K L) x w,v⟫ :=
  second_derivative_symmetric_of_eventually_of_real (h.near hx)
    ((innerSL ℝ).hasFDerivAt.comp _ hd.hasFDerivAt) v w

theorem taylor (hx : x ∈ region K L T) (hd : DifferentiableAt ℝ (gradient K L) x)
    (v : Y) : Tendsto (remainder (time K L) x v) (𝓝[>] 0)
      (𝓝 ⟪fderiv ℝ (gradient K L) x v,v⟫) := by
  have hh : HasFDerivAt (fderiv ℝ (time K L))
      ((innerSL ℝ).comp (fderiv ℝ (gradient K L) x)) x := by
    apply ((innerSL ℝ).hasFDerivAt.comp _ hd.hasFDerivAt).congr_of_eventuallyEq
    filter_upwards [h.near hx] with z hz
    exact hz.fderiv
  exact second_limit ((h.near hx).mono fun _ hz => hz.differentiableAt) hh v

theorem psd (hx : x ∈ region K L T) (hd : DifferentiableAt ℝ (gradient K L) x)
    (v : Y) : 0 ≤ ⟪fderiv ℝ (gradient K L) x v,v⟫ := by
  apply ge_of_tendsto (h.taylor hx hd v)
  have hc : Tendsto (fun t : ℝ => x+t • v) (𝓝[>] 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x+t • v) by fun_prop).continuousWithinAt
      (s:=Ioi (0:ℝ)) (x:=0) |>.tendsto
  filter_upwards [hc.eventually (h.toTube.opened.mem_nhds hx)] with t ht'
  have he := h.toTube.supports hx ht'
  rw [add_sub_cancel_left,real_inner_smul_right] at he
  rw [remainder,(h.derivative hx).fderiv,innerSL_apply_apply]
  exact div_nonneg (sub_nonneg.mpr he) (by positivity)

theorem positive {J : Type*} [LinearOrder J] [Fintype J] (d : OrthonormalBasis J ℝ Y)
    (hx : x ∈ region K L T) (hd : DifferentiableAt ℝ (gradient K L) x) :
    (Coef.mat d (fderiv ℝ (gradient K L) x)).PosSemidef :=
  Coef.positive d (h.symmetry hx hd) (h.psd hx hd)

end Control
end Sweep
end Paper
end
