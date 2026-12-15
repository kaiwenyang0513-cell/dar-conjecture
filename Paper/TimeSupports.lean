module

public import Paper.SweepMargin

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

open Equality Sections.Windows
namespace Sweep
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {K L D : Set Y} {a b c d s t r T M : ℝ} {u v w x y z : Y}
    {P Z : ℕ → Set Y} {q : ℕ → Y} {τ : ℕ → ℝ}

variable [Nontrivial Y]
namespace Tube
variable (h : Tube K L T)
include h

/-! ## Supporting hyperplanes and uniqueness of the time coordinate -/

theorem on_boundary (hy : Hit K L y t) : y ∈ face (blend K L t) (Gauge.normal (blend K L t) y) :=
  Gauge.normal_face (h.window hy.1) hy.2.1

omit [Nontrivial Y] [FiniteDimensional ℝ Y] in
theorem hit_ne (hy : Hit K L y t) : y ≠ 0 :=
  fun he => hy.2.1.2 (he.symm ▸ (h.window hy.1).zero)

omit [Nontrivial Y] [FiniteDimensional ℝ Y] in
theorem speed (hy : Hit K L y t) (hu : ‖u‖ = 1) (hf : y ∈ face (blend K L t) u) :
    0 < gap K L u := by
  have hh := Gauge.interior_lt h.second.toSolid hy.2.2
    (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero))
  rw [hf.2,blend_height h.first h.second (Ico_subset_Icc_self hy.1)] at hh
  apply pos_of_mul_pos_right (a:=1-t) _ (sub_nonneg.mpr hy.1.2.le)
  unfold gap
  linarith

omit [Nontrivial Y] [FiniteDimensional ℝ Y] in
theorem plane (hx : x ∈ face (blend K L t) u) (ht' : t ∈ Icc (0:ℝ) 1)
    (hs : s ∈ Icc (0:ℝ) 1) (hy : y ∈ blend K L s) :
    ⟪u,y-x⟫ ≤ (s-t)*gap K L u := by
  have hl := (blend_window h.first h.second hs).toSolid.le u hy
  rw [blend_height h.first h.second hs] at hl
  rw [inner_sub_right,hx.2,blend_height h.first h.second ht',gap]
  linarith

theorem order (hy : Hit K L y t) (hs : s ∈ Icc (0:ℝ) 1) (hx : y ∈ blend K L s) :
    t ≤ s := by
  have hh := h.plane (h.on_boundary hy) (Ico_subset_Icc_self hy.1) hs hx
  rw [sub_self,inner_zero_right] at hh
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hh (h.speed hy
    (Gauge.unit (h.window hy.1) (h.hit_ne hy)) (h.on_boundary hy)))

theorem unique (ht' : Hit K L y t) (hs : Hit K L y s) : t = s :=
  le_antisymm (h.order ht' (Ico_subset_Icc_self hs.1)
    ((h.window hs.1).compact.isClosed.frontier_subset hs.2.1))
    (h.order hs (Ico_subset_Icc_self ht'.1)
      ((h.window ht'.1).compact.isClosed.frontier_subset ht'.2.1))

theorem time_eq (hy : Hit K L y t) : time K L y = t := by
  have he : ∃ s, Hit K L y s := ⟨_,hy⟩
  rw [time,dite_eq_left he]
  exact h.unique he.choose_spec hy

theorem occurs (hy : y ∈ region K L T) :
    time K L y ∈ Ioo 0 T ∧ Hit K L y (time K L y) := by
  obtain ⟨t,ht',hh⟩ := h.hitting hy
  rw [h.time_eq hh]
  exact ⟨ht',hh⟩

theorem unit (hy : y ∈ region K L T) : ‖outward K L y‖ = 1 :=
  Gauge.unit (h.window (h.occurs hy).2.1) (h.nonzero hy)

theorem face_at (hy : y ∈ region K L T) :
    y ∈ face (blend K L (time K L y)) (outward K L y) :=
  h.on_boundary (h.occurs hy).2

theorem gap_pos (hy : y ∈ region K L T) : 0 < gap K L (outward K L y) :=
  h.speed (h.occurs hy).2 (h.unit hy) (h.face_at hy)

theorem supports (hx : x ∈ region K L T) (hy : y ∈ region K L T) :
    ⟪gradient K L x,y-x⟫ ≤ time K L y - time K L x := by
  rw [gradient,real_inner_smul_left,inv_mul_le_iff₀ (h.gap_pos hx),mul_comm]
  exact h.plane (h.face_at hx) (Ico_subset_Icc_self (h.occurs hx).2.1)
    (Ico_subset_Icc_self (h.occurs hy).2.1) (h.face_at hy).1

theorem later (hy : y ∈ interior L) (ht' : t ∈ Icc (0:ℝ) 1) (hs : t < T)
    (hx : y ∈ blend K L t) : y ∈ interior (blend K L T) := by
  obtain ⟨u,hu,he⟩ := reaches h.end_window y
  change ht (blend K L T) u = 1 at hu
  have hn : u ≠ 0 := by
    rintro rfl; rw [ht_zero h.end_window.toSolid] at hu; norm_num at hu
  have hh := Gauge.interior_lt h.second.toSolid hy hn
  have hl := (blend_window h.first h.second ht').toSolid.le u hx
  rw [blend_height h.first h.second ht'] at hl
  rw [Gauge.inside h.end_window,← he,← hu,blend_height h.first h.second
    (Ioo_subset_Icc_self h.duration)]
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr ht'.2)
  linarith only [mul_lt_mul_of_pos_left hh (sub_pos.mpr hs),
    mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h.duration.2.le)]

theorem region_of_hit (hy : Hit K L y t) (ht' : t ∈ Ioo (0:ℝ) T) :
    y ∈ region K L T := by
  refine ⟨⟨hy.2.2,h.later hy.2.2 (Ico_subset_Icc_self hy.1) ht'.2 (h.on_boundary hy).1⟩,fun hx => ?_⟩
  exact ht'.1.not_ge (h.order hy (left_mem_Icc.mpr zero_le_one)
    (by rwa [blend_zero K h.second.ne]))

end Tube
end Sweep
end Paper
end
