module

public import Paper.InverseVelocity
public import Mathlib.Analysis.Normed.Operator.Prod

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

/-! ## On a compact set, inversion of the space-time coordinates is stable -/

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem inverse_limit (hs : IsCompact V) (hi : V ⊆ Sweep.region K L T)
    {v : ℕ → Y} (hv : ∀ i, v i ∈ V) (hy : y ∈ V) (ht : Tendsto v atTop (𝓝 y)) :
    Tendsto (fun i => R.inverseJet (P i) (Z i) (v i)) atTop (𝓝 (R.inverseJet K L y)) := by
  obtain ⟨a,c,M,hc⟩ := h.track.bounds
  have hg := (h.moving.uniform_grad hs hi).tendsto_comp (hc.grad_cont (hi hy)).continuousWithinAt
    (tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall hv⟩)
  have ha := (((R.angle_smooth (h.tube.nonzero (hi hy)) (h.track.avoids (hi hy))).continuousAt_fderiv
    (by simp)).tendsto).comp ht
  let L₀ : (Y →L[ℝ] ℝ) × (Y →L[ℝ] X) ≃ₗᵢ[ℝ] (Y →L[ℝ] ℝ × X) :=
    ContinuousLinearMap.prodₗᵢ ℝ
  have hh := (L₀.continuous.tendsto _).comp
    ((((innerSL ℝ).continuous.tendsto _).comp hg).prodMk_nhds ha)
  have he : Tendsto (fun i => fderiv ℝ (R.recordPos (P i) (Z i)) (v i))
      atTop (𝓝 (fderiv ℝ (R.recordPos K L) y)) := by
    rw [show fderiv ℝ (R.recordPos K L) y =
      L₀ (innerSL ℝ (Sweep.gradient K L y),fderiv ℝ R.angle y) from
        ContinuousLinearMap.ext (h.track.differential (hi hy))]
    apply hh.congr'
    filter_upwards [h.tracks,h.moving.inner hs hi] with i h₁ h₂
    exact ContinuousLinearMap.ext fun w => (h₁.differential (h₂ (hv i)) w).symm
  exact (h.track.inverse_cont (hi hy)).tendsto.comp he

end Approx

end NormalChart
end Paper
end
