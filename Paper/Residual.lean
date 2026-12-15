module

public import Paper.SmoothedCartan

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

variable [MeasurableSpace Y] [BorelSpace Y] {f : ℝ → ℝ≥0∞}

open Bochner Bochner.Field Bochner.Minimum Quadratic
variable {S U : Set Y} {φ : Y → ℝ} {w : Total J} {γ : ℕ → Y → Idx J p → ℝ}

open Blur
variable {n : ℕ} {δ : ℝ} {b₀ : Idx J p → ℝ}

/-! ## Cost of the difference from a fixed pullback -/

def residual (K L : Set Y) (T : ℝ) (β : Y → Idx J p → ℝ) (b : Idx J p → ℝ) :=
  β - constantPull e K L T b

def value (K L : Set Y) (T : ℝ) (β : Y → Idx J p → ℝ) :=
  (region K L T).indicator fun y => (expense e K L β y).toReal

def errorEnergy (K L : Set Y) (T : ℝ) (β : Y → Idx J p → ℝ) (b : Idx J p → ℝ) :=
  value e K L T (residual e K L T β b)

def RegularAt (K L : Set Y) (β : Y → Idx J p → ℝ) (y : Y) :=
  DifferentiableAt ℝ (gradient K L) y ∧ expense e K L β y ≠ ⊤

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem error_nonneg (K L : Set Y) (T : ℝ) (β : Y → Idx J p → ℝ) (b : Idx J p → ℝ) (x : Y) :
    0 ≤ errorEnergy e K L T β b x :=
  indicator_nonneg (fun _ _ => ENNReal.toReal_nonneg) _

namespace Solution
variable {e} (h : Solution e K L T β)
include h

theorem tube : Tube K L T := by
  obtain ⟨_,_,_,hc⟩ := h.controls
  exact hc.toTube

theorem regular : ∀ᵐ x ∂volume.restrict (region K L T), RegularAt e K L β x := by
  obtain ⟨_,_,_,hc⟩ := h.controls
  filter_upwards [hc.regular,ae_lt_top (expense_meas e K L h.meas) h.finite]
    with x hx hf
  exact ⟨hx,hf.ne⟩

theorem value_mem : Integrable (value e K L T β) volume := by
  rw [value,integrable_indicator_iff h.tube.opened.measurableSet]
  exact integrable_toReal_of_lintegral_ne_top (expense_meas e K L h.meas).aemeasurable h.finite

theorem reference (b : Idx J p → ℝ) : MemLp (constantPull e K L T b) 2 volume := by
  obtain ⟨_,_,_,hc⟩ := h.controls
  exact hc.constant_mem e b

theorem residual_mem (b : Idx J p → ℝ) : MemLp (residual e K L T β b) 2 volume :=
  h.square.sub (h.reference b)

theorem residual_closed (b : Idx J p → ℝ) : Closed e (region K L T) (residual e K L T β b) :=
  h.closed.sub e (h.constants b) h.square (h.reference b)

theorem shifted (hx : x ∈ region K L T) (hr : RegularAt e K L β x) (b : Idx J p → ℝ) :
    expense e K L (residual e K L T β b) x ≠ ⊤ ∧
    errorEnergy e K L T β b x = value e K L T β x - 2 * (β x ⬝ᵥ b) +
      (constantPull e K L T b x ⬝ᵥ b) := by
  obtain ⟨_,_,_,hc⟩ := h.controls
  have hp : (tensor e K L p x).PosSemidef := lift_psd _ (hc.positive e hx hr.1)
  unfold errorEnergy value expense residual
  rw [indicator_of_mem hx,indicator_of_mem hx,Pi.sub_apply,constant_at e b hx,
    dotProduct_comm (_ *ᵥ b) b]
  exact cost_shift hp (show cost _ (β x) ≠ ⊤ from hr.2) b

end Solution

end Sweep
end Paper
end
