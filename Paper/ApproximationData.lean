module

public import Paper.OpenBounds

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

/-! ## Data retained on every subsequence of the recovery sequence -/

structure Approx (R N : NormalChart X Y I) (K L : Set Y) (Q : Periods X p)
    (T h₀ : ℝ) (P Z : ℕ → Set Y) (τ : ℕ → Smooth X p) : Prop where
  initial : R.Initial N K L
  duration : T ∈ Ioo (0:ℝ) 1
  speeds : Sweep.Separated K L T
  recover : R.Recovery N K L Q T h₀ P Z τ

def trials (N : NormalChart X Y I) (P Z : ℕ → Set Y) (T : ℝ) (τ : ℕ → Smooth X p)
    (i : ℕ) := N.trial d (P i) (Z i) T (τ i)

namespace Approx
variable (h : R.Approx N K L Q T h₀ P Z τ)
include h

section
omit [MeasurableSpace Y] [BorelSpace Y]

theorem subseq (hφ : Tendsto φ atTop atTop) : R.Approx N K L Q T h₀ (P ∘ φ) (Z ∘ φ) (τ ∘ φ) := by
  have u := h.recover
  obtain ⟨a,ha⟩ := u.left
  obtain ⟨b,hb⟩ := u.right
  exact ⟨h.initial,h.duration,h.speeds,u.first.subseq hφ,u.second.subseq hφ,
    ⟨a,fun _ => ha _⟩,⟨b,fun _ => hb _⟩,fun _ => u.journey _,fun _ => u.closed _,
    fun _ => u.periods _,fun r hr => hφ.eventually (u.upper r hr)⟩

theorem front (i : ℕ) : N.Front (P i) (Z i) T :=
  ⟨(h.recover.journey i).pair,(h.recover.journey i).pole,h.duration⟩

theorem tube : Tube K L T :=
  ⟨h.initial.first,h.initial.second,h.initial.transverse,h.initial.left,h.duration⟩

theorem track : R.Track K L T := ⟨h.tube,h.initial.radial.le,h.tube.control h.speeds⟩

theorem moving : Converges P Z K L T :=
  ⟨h.tube,fun i => (h.front i).tube,h.recover.first,h.recover.second⟩

theorem controls : ∃ a c M, ∀ᶠ i in atTop, Control (P i) (Z i) T a c M := by
  obtain ⟨a,ha⟩ := h.recover.left
  obtain ⟨c,M,_,_,hc⟩ := Sweep.uniform h.recover.first h.recover.second h.duration
    h.initial.transverse ha h.speeds
  exact ⟨a,c,M,hc⟩

theorem tracks : ∀ᶠ i in atTop, R.Track (P i) (Z i) T := by
  obtain ⟨a,c,M,hc⟩ := h.controls
  filter_upwards [hc] with i hi
  exact ⟨hi.toTube,(h.recover.journey i).radial.le,a,c,M,hi⟩

end

theorem on_times (hr : h₀ < r) :
    ∀ᶠ i in atTop, OnTimes d (P i) (Z i) T (Fintype.card I-p) r (N.trials d P Z T τ i) :=
  (h.recover.upper r hr).mono fun i hi => (h.front i).on_times d (τ i) hi

end Approx

end NormalChart
end Paper
end
