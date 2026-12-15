module

public import Paper.GaugeRecovery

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

open Rotations
variable {f g : Y → ℝ}

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [Nonempty I] {β : X → Idx I p → ℝ}

open DeRham Bochner.Minimum Quadratic
variable {Q : Periods X p} {S W : Set X} {w : ℝ≥0∞}

/-! ## The weak initial class

Use the local mean-square closure of smooth representatives on every
relatively compact open subset. This encodes both closedness and the
period conditions needed on the smaller domains. -/

def LocallyRep (Q : Periods X p) (U : Set X) (β : X → Idx I p → ℝ) : Prop :=
  ∀ W, IsOpen W → IsCompact (closure W) → closure W ⊆ U →
    ∃ α : ℕ → Smooth X p, (∀ n, Q.represents W (α n)) ∧
      Small (volume.restrict W) (fun n => β - R.field (α n))

structure Member (Q : Periods X p) (U : Set X) (β : X → Idx I p → ℝ) : Prop where
  meas : Measurable β
  finite : MemLp β 2 (volume.restrict U)
  localRep : R.LocallyRep Q U β

def initialValue (K L : Set Y) (Q : Periods X p) : ℝ≥0∞ :=
  ⨅ β, ⨅ _ : R.Member Q (R.contactDomain K L) β, R.radialEnergy K L K β

omit [MeasurableSpace Y] [BorelSpace Y] [Nonempty I] in
theorem near_value (h : R.initialValue K L Q < w) :
    ∃ β, R.Member Q (R.contactDomain K L) β ∧ R.radialEnergy K L K β < w := by
  simpa only [initialValue,iInf_lt_iff,exists_prop] using h

omit [MeasurableSpace Y] [BorelSpace Y] [Nonempty I] in
theorem smaller_trial (hk : Window K) (hl : Window L) (hp : Padded K a)
    (hc : R.Member Q (R.contactDomain K L) β) (hη : 0 < η)
    (ho : IsOpen W) (hs : IsCompact (closure W)) (hi : closure W ⊆ R.contactDomain K L)
    (hw : (∫⁻ x in R.contactDomain K L,
      weighted (R.multiplier K L p) (R.nearMetric K n η) β x) < w) :
    ∃ α, Q.represents W α ∧ (∫⁻ x in W, weighted (R.multiplier K L p)
      (R.nearMetric K n η) (R.field α) x) < w := by
  obtain ⟨α,ha,ht⟩ := hc.localRep W ho hs hi
  have hm : ∀ᵐ x ∂volume.restrict W, x ∈ closure W :=
    (ae_restrict_mem ho.measurableSet).mono fun _ hx => subset_closure hx
  obtain ⟨i,h⟩ := (cost_approximation (g:=fun i => R.field (α i)) hs hm
    (R.multiplier_cont hk hl hp p) (R.near_cont hk η n)
    (fun x _ => R.nearMetric_pos hk hη n x) hc.meas
    (fun i => (R.field_continuous (α i)).measurable) ht
    ((lintegral_mono_set (subset_closure.trans hi)).trans_lt hw)).exists
  exact ⟨α i,ha i,h⟩

end NormalChart
end Paper
end
