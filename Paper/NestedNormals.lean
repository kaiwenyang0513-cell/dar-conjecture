module

public import Paper.PeriodExtension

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

variable [Nontrivial Y] {A : Set ℝ} {U T : Set X}

/-! ## Nesting of the contact domains on the normal sphere -/

omit [FiniteDimensional ℝ X]

omit [Nontrivial Y] [FiniteDimensional ℝ Y] in
theorem fractions (hst : s ≤ t) (ht : t < 1) :
    0 < (1-t)/(1-s) ∧ (1-t)/(1-s) ≤ 1 := by
  have hs := sub_pos.mpr (hst.trans_lt ht)
  exact ⟨div_pos (sub_pos.mpr ht) hs,(div_le_one hs).mpr (by linarith)⟩

omit [Nontrivial Y] in
theorem point_mix (K L : Set Y) (u : Y) (hst : s ≤ t) (ht : t < 1) :
    point K L t u = ((1-t)/(1-s)) • point K L s u +
      (1-(1-t)/(1-s)) • contact L u := by
  have hn := (sub_pos.mpr (hst.trans_lt ht)).ne'
  rw [point,point,smul_add,smul_smul,div_mul_cancel₀ _ hn,smul_smul,add_assoc,← add_smul]
  rw [show (1-t)/(1-s)*s + (1-(1-t)/(1-s)) = t by field_simp; ring]

theorem Pair.nested (H : Pair K L) (hu : u ≠ 0) (hst : s ≤ t) (ht : t < 1)
    (hr : 0 ≤ r) (hs : 0 < height K L (s,u)+r) :
    0 < height K L (t,u)+r := by
  obtain ⟨ha,hb⟩ := fractions hst ht
  have hl := (rate_iff H.second).mpr (H.right.contact_mem hu).1
  have he := (rate_convex H.second).2 (mem_univ (point K L s u))
    (mem_univ (contact L u)) ha.le (sub_nonneg.mpr hb) (by linarith)
  simp only [smul_eq_mul,← point_mix K L u hst ht] at he
  change 0 < 1 - rate L (point K L s u)+r at hs
  change 0 < 1 - rate L (point K L t u)+r
  linarith [mul_lt_mul_of_pos_left hs ha,
    mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hb),
    mul_le_mul_of_nonneg_right hb hr]

theorem Pair.domain_nested (H : Pair K L) (N : NormalChart X Y I) (hst : s ≤ t) (ht : t < 1) :
    (N.chart K L).frame.model.family.domain s ⊆ (N.chart K L).frame.model.family.domain t := by
  intro x hx
  have he : 0 < height K L (s,N.u x) := hx
  simpa only [add_zero] using! H.nested (N.ne_zero _) hst ht le_rfl (by simpa using he)

end NormalChart
end Paper
end
