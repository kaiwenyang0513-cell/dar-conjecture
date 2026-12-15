module

public import Paper.ApproximationData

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

/-! ## A single weak limit of the joint forms -/

theorem square_bound : ∃ C : ℝ, ∀ᶠ i in atTop,
    MemLp (N.trials d P Z T τ i) 2 volume ∧ size volume (N.trials d P Z T τ i) ≤ C := by
  obtain ⟨a,c,M,hc⟩ := h.controls
  obtain ⟨b,_,hb'⟩ := Sweep.coercive d p T a c M
  let r := h₀ + 1
  let l := Fintype.card I-p
  have hf := allowance_finite l h.duration.2 r
  refine ⟨b*(allowance l T r univ).toReal,?_⟩
  filter_upwards [hc,h.on_times d (show h₀ < r from lt_add_one _)] with i hi hu
  apply hb' _ _ hi _ ((h.front i).trial_meas d (τ i)) _ _
    (measure_ne_top (allowance l T r) univ)
  · exact hu univ isOpen_univ _ hi.toTube.opened.measurableSet Subset.rfl
      (fun _ _ => mem_univ _)
  intro y hy
  exact indicator_of_notMem hy _

theorem extract :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ β : Y → Idx J p → ℝ,
      Quadratic.Weak volume (N.trials d (P ∘ φ) (Z ∘ φ) T (τ ∘ φ)) β := by
  obtain ⟨C,hC⟩ := h.square_bound d
  exact Quadratic.extract hC

end Approx

end NormalChart
end Paper
end
