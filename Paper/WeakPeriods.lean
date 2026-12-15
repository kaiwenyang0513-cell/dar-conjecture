module

public import Paper.CommonRectangle
public import Paper.SpatialPeriods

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
variable {R} {P Z : ℕ → Set Y} {q : ℕ → X}

open DeRham Bochner.Minimum Quadratic
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {Q : Periods X p} {S W : Set X} {β : X → Idx I p → ℝ} {α : Smooth X p}

open Sections.Coordinate
variable {J : Type*} [LinearOrder J] [Fintype J] (d : OrthonormalBasis J ℝ Y)
    {T h₀ γ : ℝ} {j : ℕ} {α₀ : Y → Idx J p → ℝ}

open Sweep
variable {τ : ℕ → Smooth X p} {φ : ℕ → ℕ} {V : Set Y}

variable {g : X → Idx I p → ℝ} {ψ : ℝ → ℝ} {J₀ : Set ℝ}

namespace Approx
variable (h : R.Approx N K L Q T h₀ P Z τ)
include h

/-! ## Passing the local period constraints to the weak limit in time averages -/

variable {d}

theorem spatial_bound (hu : Quadratic.Weak volume (N.trials d P Z T τ) α₀)
    (hs : IsCompact (closure W)) (hw : MeasurableSet W)
    (hj : IsCompact J₀) (ht : J₀ ⊆ Ioo (0:ℝ) T)
    (hi : ∀ s ∈ J₀, closure W ⊆ R.contactDomain (blend K L s) L)
    (hg : Measurable g) (hg' : MemLp g 2 (volume.restrict W))
    (hc : R.ceiling Q W g r) (hψ : Continuous ψ) (hp : Function.support ψ ⊆ J₀)
    (hn : ∀ t ∈ J₀, 0 ≤ ψ t) :
    IntegrableOn (fun s => ψ s * R.pairing d K L W α₀ g s) J₀ ∧
      (∫ s in J₀, ψ s * R.pairing d K L W α₀ g s) ≤ ∫ s in J₀, ψ s * r := by
  obtain ⟨V,H,H'⟩ := h.rectangle hs hw hj ht hi
  obtain ⟨hm,he⟩ := H.transported_pair d hg hg' hψ hp hu.limit
  refine ⟨hm,?_⟩
  rw [← he]
  have hA : ContinuousOn (R.testOp d K L p ψ) V :=
    fun _ hy => (H.track.test_cont d p hψ (H.inner hy)).continuousWithinAt
  have hB : ∀ᶠ i in atTop, ContinuousOn (R.testOp d (P i) (Z i) p ψ) V := by
    filter_upwards [H'] with i Hᵢ
    exact fun _ hy => (Hᵢ.track.test_cont d p hψ (Hᵢ.inner hy)).continuousWithinAt
  have hl := hu.uniform_test H.compact H.compact.measurableSet hA hB
    (h.uniform_test d p hψ H.compact H.inner) (H.track.angular_mem H.compact H.inner hw hg hg')
  apply le_of_tendsto hl
  filter_upwards [H'] with i Hᵢ
  obtain ⟨hf,he'⟩ := Hᵢ.transported_pair d hg hg' hψ hp (hu.each i)
  refine le_trans (le_of_eq he') ?_
  apply setIntegral_mono_on hf ((hψ.mul continuous_const).continuousOn.integrableOn_compact hj)
    hj.measurableSet
  intro s hs'
  apply mul_le_mul_of_nonneg_left _ (hn s hs')
  exact h.test_period d i Hᵢ.track (ht hs') hw
    (fun x hx => (Hᵢ.inside (show (s,x) ∈ J₀ ×ˢ W from ⟨hs',hx⟩)).2) hc

end Approx

end NormalChart
end Paper
end
