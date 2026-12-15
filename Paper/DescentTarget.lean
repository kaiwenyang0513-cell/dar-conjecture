module

public import Paper.ContactCharts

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

open Sections.Coordinate
variable {J : Type*} [LinearOrder J] [Fintype J] (d : OrthonormalBasis J ℝ Y)
    {T h₀ γ : ℝ} {j : ℕ} {α₀ : Y → Idx J p → ℝ}

/-! ## The two properties of the common limit used in the contradiction -/

def pulledEnergy (R : NormalChart X Y I) (K L : Set Y) (s : ℝ) (α : Y → Idx J p → ℝ) :=
  R.radialEnergy K L (blend K L s) (R.radialPull d (blend K L s) α)

structure Descends (R : NormalChart X Y I) (K L : Set Y) (Q : Periods X p) (T h₀ : ℝ)
    (α : Y → Idx J p → ℝ) : Prop where
  meas : Measurable α
  upper : ∀ᵐ s ∂volume.restrict (Ioo 0 T), R.pulledEnergy d K L s α ≤
    ENNReal.ofReal (((1-s)/(1-T))^(Fintype.card I-p)*h₀)
  initial : R.radialEnergy K L K (R.radialPull d K α) ≠ ⊤ →
    R.Member Q (R.contactDomain K L) (R.radialPull d K α)

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [Nonempty I] [Nontrivial Y] [FiniteDimensional ℝ Y] in
theorem blend_ball (ha : Padded K a) (hl : Window L) (ht : t ∈ Ico (0:ℝ) 1) :
    Padded (blend K L t) ((1-t)*a) := by
  rcases ht.1.eq_or_lt with he|he
  · rwa [← he,blend_zero K hl.ne,sub_zero,one_mul]
  rw [blend,add_comm]
  exact (ha.smul (sub_pos.mpr ht.2)).add (hl.smul he).toSolid

variable {d}

theorem Prepared.conclude (h : R.Prepared N (γ • K) L Q S h₀)
    (hk : Window K) (hγ : 0 < γ) (ht : T < 1)
    (hd : Fintype.card I = finrank ℝ Y-1) (ha : R.Descends d (γ • K) L Q T h₀ α₀) :
    NormalBounds d K L p γ T := by
  have hl := h.geometry.second
  obtain ⟨a,hp⟩ := h.geometry.left
  refine ⟨α₀,h₀,ha.meas,h.positive,?_,?_⟩
  · filter_upwards [ha.upper,ae_restrict_mem measurableSet_Ioo] with s hs hm
    have hu : s ∈ Ico (0:ℝ) 1 := ⟨hm.1.le,hm.2.trans ht⟩
    rw [R.interpolate_eq d hk hl hγ hu (blend_ball hp hl hu) ha.meas,← hd]
    exact hs
  rw [R.initial_eq d hk hl hγ hp ha.meas,← h.initial]
  exact fun hi => iInf_le_of_le _ (iInf_le _ (ha.initial hi))

end NormalChart
end Paper
end
