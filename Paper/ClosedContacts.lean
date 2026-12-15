module

public import Paper.TransitionEnergy
public import Paper.RemoveSmall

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

open Equality
variable (N : NormalChart X Y I)

open DeRham
variable {R N} {S : Set X} {P : Current X p} {α β : Smooth X p}

/-! ## The two charts on closures of smooth contact domains -/

structure Journey (R N : NormalChart X Y I) (K L : Set Y) (t : ℝ) : Prop where
  pair : Pair K L
  time : t ∈ Ico 0 1
  radial : rate K R.pole < rate L R.pole
  pole : gap K L N.pole ≤ 0
  axes : R.e = N.e
  ambient : R.b = N.b

def retreat (R N : NormalChart X Y I) (K L : Set Y) (t : ℝ) := R.angle ∘ N.support K L t

namespace Journey
variable (h : R.Journey N K L t)
include h

omit [FiniteDimensional ℝ X]

omit [FiniteDimensional ℝ Y] [Nontrivial Y] in
theorem restrict (hs : s ∈ Icc 0 t) : R.Journey N K L s :=
  ⟨h.pair,⟨hs.1,hs.2.trans_lt h.time.2⟩,h.radial,h.pole,h.axes,h.ambient⟩

omit [FiniteDimensional ℝ Y] [Nontrivial Y] in
theorem charts : R.Cover N K L t := ⟨h.pair,h.time,h.radial.le,h.pole⟩

theorem closed_avoid (hy : y ∈ frontier (blend K L t)) (hi : y ∈ L) :
    ‖y‖⁻¹ • y ≠ R.pole := by
  have hd := h.charts.window
  have hn : y ≠ 0 := fun he => hy.2 (he.symm ▸ hd.zero)
  have hp := inv_pos.mpr (norm_pos_iff.mpr hn)
  intro he
  have hh := h.radial
  rw [← he,rate_hom h.pair.first hp.le,rate_hom h.pair.second hp.le] at hh
  have hk := (Gauge.inside h.pair.first).mpr
    ((lt_of_mul_lt_mul_left hh hp.le).trans_le ((rate_iff h.pair.second).mpr hi))
  have hm : (1-t) • y ∈ interior ((1-t) • K) := by
    rw [interior_smul₀ (sub_pos.mpr h.time.2).ne']
    exact smul_mem_smul_set hk
  have hv := Sections.interior_sum hm (show t • y ∈ t • L from smul_mem_smul_set hi)
  rw [← add_smul,sub_add_cancel,one_smul] at hv
  exact hy.2 hv

omit [Nontrivial Y] in
theorem closed_radial (hx : x ∈ closure (R.contactDomain (blend K L t) L)) :
    R.ray (blend K L t) x ∈ L :=
  closure_minimal (show R.contactDomain (blend K L t) L ⊆ R.ray (blend K L t) ⁻¹' L from
    fun _ hx => interior_subset (s:=L) (show R.ray _ _ ∈ interior L from hx))
    (h.pair.second.compact.isClosed.preimage (R.ray_continuous h.charts.window)) hx

theorem closed_normal (hx : x ∈ closure (N.domain K L t)) :
    N.support K L t x ∈ L :=
  closure_minimal (show N.domain K L t ⊆ N.support K L t ⁻¹' L from
    fun _ hx => interior_subset (s:=L) (h.pair.at_inside hx))
    (h.pair.second.compact.isClosed.preimage (h.pair.support_smooth N t).continuous) hx

omit [Nontrivial Y] in
theorem support_boundary (x : X) : N.support K L t x ∈ frontier (blend K L t) :=
  Gauge.boundary h.charts.window.toSolid
    (h.pair.point_face (Ico_subset_Icc_self h.time) (N.unit x)) (N.ne_zero x)

omit [Nontrivial Y] in
theorem support_ne (x : X) : N.support K L t x ≠ 0 :=
  fun he => (h.support_boundary x).2 (he.symm ▸ h.charts.window.zero)

theorem radial_compact : IsCompact (closure (R.contactDomain (blend K L t) L)) :=
  (R.radial_compact h.pair.first h.pair.second h.radial).of_isClosed_subset isClosed_closure
    (closure_mono (R.radial_inclusion h.pair.first h.pair.second (Ico_subset_Icc_self h.time)))

theorem normal_compact : IsCompact (closure (N.domain K L t)) := by
  obtain ⟨U,hu,hU⟩ := h.pair.confines isCompact_singleton (singleton_subset_iff.mpr h.time) h.pole
  exact hu.of_isClosed_subset isClosed_closure (closure_minimal (hU _ rfl) hu.isClosed)

theorem retreat_maps (hx : x ∈ N.domain K L t) :
    R.retreat N K L t x ∈ R.contactDomain (blend K L t) L ∧
      R.transfer N (blend K L t) (R.retreat N K L t x) = x := by
  obtain ⟨z,hz,rfl⟩ := h.charts.bijection.surjOn hx
  unfold retreat
  rw [Function.comp_apply,h.charts.inverse hz]
  exact ⟨hz,rfl⟩

end Journey

end NormalChart
end Paper
end
