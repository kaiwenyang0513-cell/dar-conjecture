module

public import Paper.PeriodPath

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

/-! ## Joint continuity of the smooth family on a closed time interval -/

namespace Pair
omit [FiniteDimensional ℝ X]

theorem radial_nested (H : Pair K L) (R : NormalChart X Y I)
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (hst : s ≤ t) :
    R.contactDomain (blend K L t) L ⊆ R.contactDomain (blend K L s) L := by
  intro x hx
  rw [R.radial_section (blend_window H.first H.second ht) H.second] at hx
  rw [R.radial_section (blend_window H.first H.second hs) H.second]
  intro hh
  have hi := (H.stage_iff hs).mpr ⟨project_mem H.second _,hh⟩
  exact hx ((H.stage_iff ht).mp
    (H.cut_mono (fun _ _ => hst) (fun _ _ => ht.2) hi)).2

end Pair

namespace Journey
variable (h : R.Journey N K L t)
include h

omit [FiniteDimensional ℝ X]

theorem in_radial (hs : s ∈ Icc 0 t) :
    R.contactDomain (blend K L t) L ⊆ R.contactDomain (blend K L s) L :=
  h.pair.radial_nested R (Ico_subset_Icc_self (h.restrict hs).time)
    (Ico_subset_Icc_self h.time) hs.2

theorem in_normal (hs : s ∈ Icc 0 t) : N.domain K L s ⊆ N.domain K L t :=
  h.pair.domain_nested N hs.2 h.time.2

theorem regular_normal (hu : ‖u‖ = 1) (hx : unitize (point K L t u) = R.u x) :
    R.normal (blend K L t) x = u := by
  have hm := h.pair.point_face (Ico_subset_Icc_self h.time) hu
  have hn := h.pair.point_nonzero (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero))
    (Ico_subset_Icc_self h.time)
  obtain ⟨r,hr⟩ := h.charts.smooth.padded
  rw [normal,← hx,unitize,normal_same_ray h.charts.window hr hn
    (inv_pos.mpr (norm_pos_iff.mpr hn))]
  exact normal_at h.charts.window hr hu hm

theorem normal_path (s : Icc 0 t) (x : X) :
    ContinuousAt (fun z : Icc 0 t × X => R.normal (blend K L z.1.val) z.2) (s,x) := by
  let F (z : Icc 0 t × X) := R.normal (blend K L z.1.val) z.2
  apply tendsto_def.mpr
  intro W hW
  let U := interior W
  have ho : IsOpen U := isOpen_interior
  have hi : F (s,x) ∈ U := mem_interior_iff_mem_nhds.mpr hW
  have hh : ∀ᶠ z in 𝓝 (s,x), ∀ u ∈ sphere (0:Y) 1,
      unitize (point K L z.1.val u) = R.u z.2 → u ∈ U := by
    apply Barrier.tube (isCompact_sphere _ _)
    intro v hv
    have hu := mem_sphere_zero_iff_norm.mp hv
    have hn := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
    by_cases he : unitize (point K L s.val v) = R.u x
    · have h₁ : v ∈ U := ((h.restrict s.property).regular_normal hu he) ▸ hi
      filter_upwards [continuous_snd.continuousAt.eventually
        (ho.mem_nhds h₁)] with z hz
      exact fun _ => hz
    let M := (Icc 0 t × X) × Y
    have h₁ : ContinuousAt (fun z : M => point K L z.1.1.val z.2) ((s,x),v) :=
      (h.pair.point_smooth hn s.val).continuousAt.comp (x:=((s,x),v))
        (f:=fun z : M => (z.1.1.val,z.2)) (by fun_prop)
    have h₂ := h.pair.point_nonzero hn (Ico_subset_Icc_self (h.restrict s.property).time)
    have h₃ : ContinuousAt (fun z : M => R.u z.1.2) ((s,x),v) :=
      R.smooth.continuous.continuousAt.comp (f:=fun z : M => z.1.2) (by fun_prop)
    have h₄ := (((h₁.norm.inv₀ (norm_ne_zero_iff.mpr h₂)).smul h₁).sub h₃).eventually_ne
      (sub_ne_zero.mpr he)
    exact h₄.mono fun _ hn he' => False.elim (hn (sub_eq_zero.mpr he'))
  filter_upwards [hh] with z hz
  have H := (h.restrict z.1.property).charts
  exact interior_subset (s:=W) (hz _ (mem_sphere_zero_iff_norm.mpr (R.normal_unit H.window z.2))
    (by rw [H.point_eq]; exact R.ray_direction H.window _))

end Journey

end NormalChart
end Paper
end
