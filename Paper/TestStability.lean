module

public import Paper.TestTransport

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

/-! ## Uniform convergence of the transported test operator -/

variable {ψ : ℝ → ℝ}
omit [MeasurableSpace Y] [BorelSpace Y]

theorem test_limit (p : ℕ) (hψ : Continuous ψ) (hs : IsCompact V)
    (hi : V ⊆ Sweep.region K L T) {v : ℕ → Y}
    (hv : ∀ i, v i ∈ V) (hy : y ∈ V) (ht : Tendsto v atTop (𝓝 y)) :
    Tendsto (fun i => R.testOp d (P i) (Z i) p ψ (v i)) atTop (𝓝 (R.testOp d K L p ψ y)) := by
  have hc : ContinuousAt (time K L) y := (h.track.smooth (hi hy)).continuousAt.fst
  have ht' := (h.moving.uniform_time hs hi).tendsto_comp hc.continuousWithinAt
    (tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall hv⟩)
  have hh := h.inverse_limit hs hi hv hy ht
  exact (((hψ.tendsto _).comp ht').div ((R.jac_continuous.tendsto _).comp hh)
    (h.track.jet_pos (hi hy)).ne').smul (((R.transport_cont d p).tendsto _).comp hh)

theorem uniform_test (p : ℕ) (hψ : Continuous ψ) (hs : IsCompact V)
    (hi : V ⊆ Sweep.region K L T) :
    TendstoUniformlyOn (fun i => R.testOp d (P i) (Z i) p ψ)
      (R.testOp d K L p ψ) atTop V := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  apply compact_test hs
  intro k hk v hv y hy ht
  have ha := ((h.track.test_cont d p hψ (hi hy)).tendsto.comp ht).dist
    ((h.subseq hk).test_limit d p hψ hs hi hv hy ht)
  rw [dist_self] at ha
  exact ha.eventually (gt_mem_nhds hε)

end Approx

end NormalChart
end Paper
end
