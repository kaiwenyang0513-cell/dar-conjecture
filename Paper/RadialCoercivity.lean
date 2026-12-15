module

public import Paper.BlockBound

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

/-! ## Coercivity at the initial time -/

theorem Initial.coercive (h : R.Initial N K L) (p : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ β : X → Idx I p → ℝ, Measurable β →
      R.radialEnergy K L K β ≠ ⊤ →
      MemLp β 2 (volume.restrict (R.contactDomain K L)) ∧
      ENNReal.ofReal (c * size (volume.restrict (R.contactDomain K L)) β) ≤
        R.radialEnergy K L K β := by
  obtain ⟨a,ha⟩ := h.left
  obtain ⟨B,hB,hb⟩ := R.block_bound h.first ha h.compact p
  obtain ⟨c,hc,h₀⟩ := h.floor p
  refine ⟨c * B⁻¹,by positivity,fun β hm he => ?_⟩
  rw [R.radial_formula h.first ha] at he ⊢
  refine l2_lower (by positivity) ?_ hm.aestronglyMeasurable he
  filter_upwards [ae_restrict_mem (R.contact_open h.first L).measurableSet] with x hx
  rw [weighted,mul_assoc,ENNReal.ofReal_mul hc.le]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (h₀ x (subset_closure hx)))
    (norm_lower hB (hb x (subset_closure hx)) _)

end NormalChart
end Paper
end
