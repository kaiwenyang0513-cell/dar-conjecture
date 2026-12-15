module

public import Paper.PeriodTimes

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

variable {g : X → Idx I p → ℝ} {C₀ : ℝ}

/-! ## A single area measure dominates all times -/

omit [Nontrivial Y] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y]
    [BorelSpace Y] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem opposite_sum (hk : Window K) (hl : Window L) (ht : t ∈ Icc (0:ℝ) 1) :
    blend K L t + blend K L (1-t) = K + L := by
  have hh := sub_nonneg.mpr ht.2
  rw [blend,blend,sub_sub_cancel,add_add_add_comm,← hk.convex.add_smul hh ht.1,
    ← hl.convex.add_smul ht.1 hh,sub_add_cancel,add_sub_cancel,one_smul,one_smul]

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem area_dominates (R : NormalChart X Y I) [Nonempty I] (hk : Window K) (hl : Window L)
    (ht : t ∈ Icc (0:ℝ) 1) :
    Area.marginal (blend K L t) ≤ Area.marginal (K+L) := by
  have hv : 1-t ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have hd : Fintype.card I+1 = finrank ℝ Y := by
    rw [finrank_eq_card_basis R.b.toBasis,Fintype.card_option]
  have hp := Fintype.card_pos (α:=I)
  have hm := Area.area_bm hp hd (blend_window hk hl ht) (blend_window hk hl hv)
  rw [opposite_sum hk hl ht] at hm
  apply hm
  intro s hs
  have hc : 1 ≤ Area.cost (Fintype.card I) s := by
    rw [Area.cost,mul_comm,← inv_le_iff_one_le_mul₀ hs.1]
    exact le_self_pow₀ (one_le_inv₀ hs.1 |>.mpr hs.2.le) hp.ne'
  intro S
  rw [Area.plane,Measure.add_apply,Measure.smul_apply,smul_eq_mul]
  exact le_add_right ((one_mul _).symm.le.trans (mul_le_mul_left
    (ENNReal.one_le_ofReal.mpr hc) _))

omit [Nontrivial Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem reduce_ball (ha : Padded D a) (hb : 0 < b) (hle : b ≤ a) : Padded D b := by
  obtain ⟨_,C,hc,hv,hn,he⟩ := ha
  have h := (ball_window (X:=Y))
  refine ⟨hb,(a-b) • ballRef Y + C,(h.compact.smul _).add hc,(h.convex.smul _).add hv,
    h.ne.smul_set.add hn,?_⟩
  rw [he,← add_assoc,← h.convex.add_smul hb.le (sub_nonneg.mpr hle),add_sub_cancel]

end NormalChart
end Paper
end
