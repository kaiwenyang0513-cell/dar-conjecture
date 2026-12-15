module

public import Paper.ConstantPull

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

/-! ## Distributional closedness of the common limit and the reference forms -/

theorem constant_closed (v : Idx J p → ℝ) :
    Sweep.Closed d (Sweep.region K L T) (constantPull d K L T v) := by
  obtain ⟨a,c,M,hc⟩ := h.track.bounds
  obtain ⟨a',c',M',hb⟩ := h.controls
  intro ψ hψ hk hi w
  have := isFiniteMeasure_restrict.mpr (hk.measure_lt_top (μ:=volume)).ne
  have ht := h.moving.tensor_limit d hc hb hk hi p
  have hm := hk.measurableSet
  have hn := h.moving.inner hk hi
  have hl := ht.pull (hc.bounded d hm hi p) (by
    filter_upwards [hb,hn] with n ha hu
    exact ha.bounded d hm hu p) v (test_mem d p hψ hk w)
  have hz := tendsto_nhds_unique hl (tendsto_const_nhds.congr'
    (hn.mono fun n hu => ((h.front n).closed_tensor d v ψ hψ hk hu w).symm))
  refine Eq.trans ?_ hz
  apply integral_congr_ae
  filter_upwards [(hc.constant_ae d v).filter_mono
    (ae_mono (Measure.restrict_mono_set _ hi))] with y hy
  exact congrArg (fun q => q ⬝ᵥ testField d p ψ w y) hy

variable {d}
theorem closed (hw : Quadratic.Weak volume (N.trials d P Z T τ) α₀) :
    Sweep.Closed d (Sweep.region K L T) α₀ :=
  Sweep.closed_limit d hw (fun n => (h.front n).closed d (h.recover.closed n))
    (fun _ hk hi => h.moving.inner hk hi)

theorem finite (hw : Quadratic.Weak volume (N.trials d P Z T τ) α₀) :
    (∫⁻ y in Sweep.region K L T, expense d K L α₀ y) ≠ ⊤ := by
  have := allowance_finite (Fintype.card I-p) h.duration.2 h₀
  exact ne_top_of_le_ne_top (measure_ne_top _ univ)
    (h.time_bound hw univ isOpen_univ _ h.tube.opened.measurableSet Subset.rfl
      (fun _ _ => mem_univ _))

end Approx

end NormalChart
end Paper
end
