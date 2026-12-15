module

public import Paper.InitialPullLimit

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

/-! ## The pullback at time zero represents the original class -/

variable [Nonempty I] {d} {η : Y → Idx J p → ℝ}

theorem initial_class (hu : Quadratic.Weak volume (N.trials d P Z T τ) α₀)
    (ha : Measurable η) (he : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      let D := blend K L s
      (R.spatialPull d D α₀ =ᵐ[volume.restrict (R.contactDomain D L)] R.radialPull d D η) ∧
      R.pulledEnergy d K L s η ≤ ENNReal.ofReal (((1-s)/(1-T))^(Fintype.card I-p)*h₀))
    (hf : R.radialEnergy K L K (R.radialPull d K η) ≠ ⊤) :
    R.Member Q (R.contactDomain K L) (R.radialPull d K η) := by
  obtain ⟨a,hh⟩ := h.initial.left
  have hm := R.radialPull_measurable d h.initial.first hh ha
  obtain ⟨c,hc,hc'⟩ := h.initial.coercive p
  have h₀' := (hc' _ hm hf).1
  refine ⟨hm,h₀',fun W hw hs hi => ?_⟩
  have hb := h₀'.mono_measure (Measure.restrict_mono_set _ (subset_closure.trans hi))
  apply R.rep_of_bound hs hb
  intro g hg hg' r hr
  obtain ⟨t,ht,hh'⟩ := h.period_times hu hs hw.measurableSet hi hg hg' hr he
  have hc : Continuous (fun s => ((1-s)/(1-T))^(Fintype.card I-p)*h₀) :=
    (Sweep.factor_cont (Fintype.card I-p) T).mul continuous_const
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=T)).exists_bound_of_continuousOn hc.continuousOn
  have hi' (i) := (hh' i).2.1
  have hu' (i) := (hh' i).1
  have he' (i) : R.pulledEnergy d K L (t i) η ≤ ENNReal.ofReal C :=
    (hh' i).2.2.1.2.trans (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans
      (hC _ (Ioo_subset_Icc_self (hu' i)))))
  apply le_of_tendsto (h.track.pull_limit hw hs ha hb hu' ht hi' he' hg')
  filter_upwards with i
  apply le_trans _ (hh' i).2.2.2
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [((hh' i).2.2.1.1).filter_mono
    (ae_mono (Measure.restrict_mono_set volume (subset_closure.trans (hi' i))))] with x hx
  exact congrArg (fun a => a ⬝ᵥ g x) hx.symm

end Approx

end NormalChart
end Paper
end
