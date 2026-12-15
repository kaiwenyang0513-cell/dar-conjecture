module

public import Paper.JointMetric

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

open Compound
variable [Nontrivial Y] {J : Type*} [LinearOrder J] [Fintype J] (e : OrthonormalBasis J ℝ Y)
    {p : ℕ} {β : Y → Idx J p → ℝ}

/-! ## The joint density with respect to ambient volume -/

def tensor (K L : Set Y) (p : ℕ) (y : Y) :=
  lift p (Coef.mat e (fderiv ℝ (gradient K L) y))

def expense (K L : Set Y) (β : Y → Idx J p → ℝ) (y : Y) :=
  cost (tensor e K L p y) (β y)

def clock (K L : Set Y) (T : ℝ) := (region K L T).indicator (time K L)

def weighted (K L : Set Y) (T : ℝ) (β : Y → Idx J p → ℝ) (f : ℝ → ℝ≥0∞) (y : Y) :=
  f (clock K L T y) * expense e K L β y

variable [MeasurableSpace Y] [BorelSpace Y] {f : ℝ → ℝ≥0∞}

def accumulated (K L : Set Y) (T : ℝ) (β : Y → Idx J p → ℝ) (f : ℝ → ℝ≥0∞) :=
  ∫⁻ y in region K L T, weighted e K L T β f y

theorem tensor_meas (K L : Set Y) (i j : Idx J p) :
    Measurable fun y => tensor e K L p y i j :=
  (Coef.minor_cont e i j).measurable.comp (measurable_fderiv ℝ (gradient K L))

theorem expense_meas (K L : Set Y) (hβ : Measurable β) :
    Measurable (expense e K L β) :=
  measurable_cost (tensor_meas e K L) hβ

omit [MeasurableSpace Y] [BorelSpace Y] [Nontrivial Y] [FiniteDimensional ℝ Y] in
theorem clock_eq (hy : y ∈ region K L T) : clock K L T y = time K L y :=
  indicator_of_mem hy _

omit [Nontrivial Y] [FiniteDimensional ℝ Y] in
theorem clock_meas (h : Tube K L T) (hc : ContinuousOn (time K L) (region K L T)) :
    Measurable (clock K L T) := by
  classical
  rw [clock,← piecewise_eq_indicator]
  exact hc.measurable_piecewise continuousOn_const h.opened.measurableSet

theorem weighted_meas (h : Tube K L T) (hc : ContinuousOn (time K L) (region K L T))
    (hβ : Measurable β) (hf : Measurable f) : Measurable (weighted e K L T β f) :=
  (hf.comp (clock_meas h hc)).mul (expense_meas e K L hβ)

theorem Control.tensor_positive (h : Control K L T a c M) (p : ℕ) :
    ∀ᵐ x ∂volume.restrict (region K L T), (tensor e K L p x).PosSemidef := by
  filter_upwards [h.regular,ae_restrict_mem h.toTube.opened.measurableSet] with x hh hx
  exact lift_psd _ (h.positive e hx hh)

end Sweep
end Paper
end
