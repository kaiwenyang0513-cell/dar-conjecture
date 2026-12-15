module

public import Paper.DescentTarget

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

/-! ## Using time as the vertical coordinate on the joint graph

Over the open contact portion the support speed is positive. The joint
hypersurface is therefore a graph over ambient position. Its height is the
unique time at which the position enters the interpolated body. -/

def region (K L : Set Y) (T : ℝ) := (interior L ∩ interior (blend K L T)) \ K

def Hit (K L : Set Y) (y : Y) (t : ℝ) :=
  t ∈ Ico (0:ℝ) 1 ∧ y ∈ frontier (blend K L t) ∧ y ∈ interior L

def time (K L : Set Y) (y : Y) : ℝ :=
  open scoped Classical in
  if h : ∃ t, Hit K L y t then h.choose else 0

structure Tube (K L : Set Y) (T : ℝ) : Prop where
  first : Window K
  second : Window L
  apart : Transverse K L
  rolling : ∃ a, Padded K a
  duration : T ∈ Ioo (0:ℝ) 1

namespace Tube

variable (h : Tube K L T)
include h

omit [FiniteDimensional ℝ Y]

theorem end_window : Window (blend K L T) :=
  blend_window h.first h.second (Ioo_subset_Icc_self h.duration)

theorem opened : IsOpen (region K L T) :=
  (isOpen_interior.inter isOpen_interior).sdiff h.first.compact.isClosed

theorem nonzero (hy : y ∈ region K L T) : y ≠ 0 :=
  fun he => hy.2 (he.symm ▸ interior_subset h.first.zero)

theorem window (ht' : t ∈ Ico (0:ℝ) 1) : Window (blend K L t) :=
  blend_window h.first h.second (Ico_subset_Icc_self ht')

theorem ball (ht' : t ∈ Ico (0:ℝ) 1) : ∃ a, Padded (blend K L t) a := by
  obtain ⟨a,ha⟩ := h.rolling
  exact ⟨_,NormalChart.blend_ball ha h.second ht'⟩

theorem in_bounds (ht' : t ∈ Icc (0:ℝ) T) : t ∈ Ico (0:ℝ) 1 :=
  ⟨ht'.1,ht'.2.trans_lt h.duration.2⟩

end Tube
variable [Nontrivial Y]

def outward (K L : Set Y) (y : Y) := Gauge.normal (blend K L (time K L y)) y
def gradient (K L : Set Y) (y : Y) := (gap K L (outward K L y))⁻¹ • outward K L y

theorem rate_blend (hk : Window K) (hl : Window L) (ht' : T ∈ Icc (0:ℝ) 1) (y : Y) :
    ContinuousOn (fun t => rate (blend K L t) y) (Icc (0:ℝ) T) := by
  rw [continuousOn_iff_continuous_domRestrict,continuous_iff_seqContinuous]
  intro w z hw
  have hi (i : ℕ) : (w i).val ∈ Icc (0:ℝ) 1 := ⟨(w i).property.1,(w i).property.2.trans ht'.2⟩
  have hv := (continuous_subtype_val.tendsto z).comp hw
  exact ((constant hk).mixture (constant hl) hi hv).gauge (tendsto_const_nhds (x:=y))

theorem Tube.hitting (h : Tube K L T) (hy : y ∈ region K L T) :
    ∃ t ∈ Ioo (0:ℝ) T, Hit K L y t := by
  have h₀ : 1 < rate (blend K L 0) y := by
    rw [blend_zero K h.second.ne,← not_le,rate_iff h.first]
    exact hy.2
  have h₁ := (Gauge.inside h.end_window).mp hy.1.2
  obtain ⟨t,ht',he⟩ := intermediate_value_Icc' h.duration.1.le
    (rate_blend h.first h.second (Ioo_subset_Icc_self h.duration) y) ⟨h₁.le,h₀.le⟩
  have hs := h.in_bounds ht'
  exact ⟨t,⟨ht'.1.lt_of_ne (by rintro rfl; exact h₀.ne he.symm),
    ht'.2.lt_of_ne (by rintro rfl; exact h₁.ne he)⟩,hs,(Gauge.edge (h.window hs)).mpr he,hy.1.1⟩

end Sweep
end Paper
end
