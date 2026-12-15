module

public import Paper.TransferredTrial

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

/-! ## Recovery of the initial infimum with uniform ball summands -/

structure Approximants (R N : NormalChart X Y I) (K L : Set Y) (Q : Periods X p) (d : ℝ)
    (P Z : ℕ → Set Y) (α : ℕ → Smooth X p) : Prop where
  first : Limit P K
  second : Limit Z L
  left : ∃ a, ∀ i, Padded (P i) a
  right : ∃ b, ∀ i, Padded (Z i) b
  journeys : ∀ᶠ i in atTop, ∀ t ∈ Ico (0:ℝ) 1, R.Journey N (P i) (Z i) t
  periods : ∀ i, Q.represents (R.contactDomain (P i) (Z i)) (α i)
  upper : ∀ r : ℝ, d < r → ∀ᶠ i in atTop, R.radialEnergy (P i) (Z i) (P i) (R.field (α i)) +
    ENNReal.ofReal (Blur.radius i) < ENNReal.ofReal r

theorem Initial.recovery (h : R.Initial N K L) {d : ℝ} (hd : 0 ≤ d)
    (he : R.initialValue K L Q = ENNReal.ofReal d) :
    ∃ P Z α, R.Approximants N K L Q d P Z α := by
  have hw (i : ℕ) : R.initialValue K L Q < ENNReal.ofReal (d + Blur.radius i) := by
    rw [he,ENNReal.ofReal_lt_ofReal_iff_of_nonneg hd]
    exact lt_add_of_pos_right d (Blur.positive i)
  choose k hk α hα using fun i => h.select_trial (hw i) (Blur.positive i) i
  have ht : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  let P (i) := R.low K (k i) (Blur.radius i)
  let Z (i) := R.high L (k i) (Blur.radius i)
  have hP : Limit P K := regularized_limit R.b h.first ht Blur.positive Blur.shrink
  have hZ : Limit Z L := regularized_limit R.b h.second ht (δ₀:=fun i => 2*Blur.radius i)
    (fun i => mul_pos two_pos (Blur.positive i)) (by simpa using Blur.shrink.const_mul 2)
  obtain ⟨a,ha⟩ := h.left
  obtain ⟨b,hb⟩ := h.right
  obtain ⟨C,hC,hu⟩ := difference h.first ha
  obtain ⟨B,hB,hv⟩ := difference h.second hb
  have hp (i) : SmoothBody (P i) ∧ Padded (P i) (2*(C+2))⁻¹ :=
    approx_smooth R.b h.first (Blur.positive i) ((Blur.upper _).trans (by norm_num)) hC hu _
  have hz (i) : SmoothBody (Z i) ∧ Padded (Z i) (2*(B+2))⁻¹ :=
    approx_smooth R.b h.second (mul_pos two_pos (Blur.positive i))
      (by linarith [Blur.upper i]) hB hv _
  refine ⟨P,Z,α,hP,hZ,⟨_,fun i => (hp i).2⟩,⟨_,fun i => (hz i).2⟩,
    h.journey hP hZ (fun i => (hp i).1) (fun i => (hz i).1),
    fun i => (hα i).periods,fun r hr => ?_⟩
  exact h.transfer_limit (idx:=k) hP hZ (fun i => (hp i).2) hα
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hd).mpr hr)

end NormalChart
end Paper
end
