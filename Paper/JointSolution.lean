module

public import Paper.ClosedLimit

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

open Bochner Bochner.Field Bochner.Minimum DeRham Quadratic
variable {S U : Set Y} {φ : Y → ℝ} {w : Total J} {γ : ℕ → Y → Idx J p → ℝ}

/-! ## Hypotheses for the descent on fibers -/

structure Solution (e : OrthonormalBasis J ℝ Y) (K L : Set Y) (T : ℝ)
    (β : Y → Idx J p → ℝ) : Prop where
  controls : ∃ a c M, Control K L T a c M
  meas : Measurable β
  square : MemLp β 2 volume
  closed : Closed e (region K L T) β
  constants : ∀ v : Idx J p → ℝ, Closed e (region K L T) (constantPull e K L T v)
  finite : (∫⁻ y in region K L T, expense e K L β y) ≠ ⊤

end Sweep
namespace NormalChart
variable {X Y I : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [LinearOrder I] [Fintype I]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] {K L D : Set Y} {i j : I} {x v : X}
    {s t r : ℝ} {z : ℝ × X} {u w : Y}
variable {N : NormalChart X Y I}

open WithLp
variable {R : NormalChart X Y I} {a b c : ℝ} {p : ℕ} {A U : Set X} {y : Y}

variable (R : NormalChart X Y I)

variable [Nontrivial Y]

open Compound RegularGauge
variable {B C η δ : ℝ} {n : ℕ}

open Equality Windows
variable {R} {P Z : ℕ → Set Y} {q : ℕ → X} {H : ℝ≥0∞}

open DeRham Bochner.Minimum Quadratic
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {Q : Periods X p} {S W : Set X} {β : X → Idx I p → ℝ} {α : Smooth X p}

open Sections.Coordinate
variable {J : Type*} [LinearOrder J] [Fintype J] (d : OrthonormalBasis J ℝ Y)
    {T h₀ γ : ℝ} {j : ℕ} {α₀ : Y → Idx J p → ℝ}

open Sweep
variable {τ : ℕ → Smooth X p} {φ : ℕ → ℕ} {V : Set Y}

namespace Approx
variable (h : R.Approx N K L Q T h₀ P Z τ)
include h

variable {d}

theorem solution (hw : Quadratic.Weak volume (N.trials d P Z T τ) α₀) :
    Solution d K L T α₀ :=
  ⟨h.track.bounds,hw.measurable,hw.limit,h.closed hw,h.constant_closed d,h.finite hw⟩

variable (d)

theorem joint_limit :
    ∃ P Z τ β, R.Approx N K L Q T h₀ P Z τ ∧
      Quadratic.Weak volume (N.trials d P Z T τ) β ∧ Solution d K L T β ∧
      OnTimes d K L T (Fintype.card I-p) h₀ β := by
  obtain ⟨φ,hφ,β,hw⟩ := h.extract d
  have u := h.subseq hφ.tendsto_atTop
  exact ⟨_,_,_,_,u,hw,u.solution hw,u.time_bound hw⟩

end Approx

end NormalChart
end Paper
end
