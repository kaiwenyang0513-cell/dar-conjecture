module

public import Paper.StableDomains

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
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] [Nonempty I]
    {Q : Periods X p} {S W : Set X} {β : X → Idx I p → ℝ} {α : Smooth X p}

/-! ## Choosing the angular smoothing scale after the radial increment -/

def low (R : NormalChart X Y I) (K : Set Y) (n : ℕ) (η : ℝ) :=
  approx R.b K n η

def high (R : NormalChart X Y I) (L : Set Y) (n : ℕ) (η : ℝ) :=
  approx R.b L n (2*η)

structure Selected (R : NormalChart X Y I) (K L : Set Y)
    (Q : Periods X p) (n : ℕ) (η : ℝ) (α : Smooth X p) (H : ℝ≥0∞) : Prop where
  inside : closure (R.contactDomain (R.low K n η) (R.high L n η)) ⊆ R.contactDomain K L
  periods : Q.represents (R.contactDomain (R.low K n η) (R.high L n η)) α
  upper : (∫⁻ x in R.contactDomain (R.low K n η) (R.high L n η), weighted (R.multiplier K L p)
    (R.nearMetric K n η) (R.field α) x) < H

theorem Initial.select_trial (h : R.Initial N K L)
    (hw : R.initialValue K L Q < H) (hη : 0 < η) (j : ℕ) :
    ∃ n ≥ j, ∃ α, R.Selected K L Q n η α H := by
  obtain ⟨β,hβ,hb⟩ := R.near_value hw
  obtain ⟨a,ha⟩ := h.left
  obtain ⟨φ,hφ,hh⟩ := R.block_limit h.first ha
  have hu := R.fixed_metric h.first h.second ha h.radial hβ.meas hβ.finite hb hη hh
  obtain ⟨i,hi,hN,hD⟩ := (hu.and (hφ.tendsto_atTop.eventually
    ((eventually_ge_atTop j).and (strict_domain R.b h.first h.second hη)))).exists
  have hk : Window (R.low K (φ i) η) := approx_window R.b h.first hη _
  have hl : Window (R.high L (φ i) η) := approx_window R.b h.second (by positivity) _
  have hs : closure (R.contactDomain (R.low K (φ i) η) (R.high L (φ i) η)) ⊆
      R.contactDomain K L := by
    intro x hx
    rw [R.contact_iff h.first h.second]
    apply hD _ (R.unit _)
    have hm := (rate_iff hl).mpr (R.closure_ray hk hl hx)
    rw [ray,project,rate_hom hl (inv_pos.mpr (rate_pos hk (R.ne_zero x))).le,
      inv_mul_le_iff₀ (rate_pos hk (R.ne_zero x)),mul_one] at hm
    exact hm
  have hc := h.compact.of_isClosed_subset isClosed_closure (hs.trans subset_closure)
  obtain ⟨α,hα,hE⟩ := R.smaller_trial h.first h.second ha hβ hη
    (R.contact_open hk _) hc hs hi
  exact ⟨_,hN,α,hs,hα,hE⟩

end NormalChart
end Paper
end
