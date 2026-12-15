module

public import Paper.NormalSlab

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

open Equality
variable {a b c d q : ℝ} {F G : Y → ℝ} {y : Y}

/-! ## Each point added to the intersection has one entry time -/

namespace Pair

omit [FiniteDimensional ℝ Y] [Nontrivial Y] in
theorem level_continuous (H : Pair K L) :
    Continuous (fun z : ℝ × Y => level K L z.1 z.2) :=
  ((continuous_const.sub continuous_fst).mul (H.first.continuous.comp continuous_snd)).add
    (continuous_fst.mul (H.second.continuous.comp continuous_snd))

omit [Nontrivial Y] in
theorem first_time (H : Pair K L) (ha : a ∈ Ioo (0:ℝ) 1) (hb : b < 1) (hab : a ≤ b)
    (hy : y ∈ stage K L b) (h₀ : y ∉ stage K L a) :
    ∃ s ∈ Ioc a b, ∃ u : Y, ‖u‖ = 1 ∧ point K L s u = y := by
  let S := {s ∈ Icc a b | ∀ u : Y, ‖u‖ = 1 → ⟪u,y⟫ ≤ level K L s u}
  have hs : IsCompact S := by
    change IsCompact (Icc a b ∩ {s | ∀ u : Y, ‖u‖ = 1 → ⟪u,y⟫ ≤ level K L s u})
    simp only [ofPred_forall]
    exact isCompact_Icc.inter_right (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (H.level_continuous.comp (continuous_id.prodMk continuous_const)))
  obtain ⟨s,⟨hs,he⟩,hm⟩ := hs.exists_isMinOn ⟨b,right_mem_Icc.mpr hab,hy.2⟩
    (continuousOn_id (s:=S))
  have ht : a < s := hs.1.lt_of_ne fun h => h₀ ⟨hy.1,h.symm ▸ he⟩
  have hi : s ∈ Ioo (0:ℝ) 1 := ⟨ha.1.trans ht,hs.2.trans_lt hb⟩
  refine ⟨s,⟨ht,hs.2⟩,?_⟩
  by_cases h : ∃ u : Y, ‖u‖ = 1 ∧ ⟪u,y⟫ = level K L s u
  · obtain ⟨u,hu,hu'⟩ := h
    have hn := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
    have hd := H.smooth_blend hi
    have hf : y ∈ face (blend K L s) u :=
      ⟨((H.stage_iff (Ioo_subset_Icc_self hi)).mp ⟨hy.1,he⟩).2,
        hu'.trans (blend_height H.first H.second (Ioo_subset_Icc_self hi) u).symm⟩
    exact ⟨u,hu,(hd.contact_eq hn (H.point_face (Ioo_subset_Icc_self hi) hu)).symm.trans
      (hd.contact_eq hn hf)⟩
  have hn : ∀ᶠ r in 𝓝 s, ∀ u ∈ sphere (0:Y) 1, ⟪u,y⟫ < level K L r u := by
    apply Barrier.tube (isCompact_sphere _ _)
    intro u hu
    have hv := mem_sphere_zero_iff_norm.mp hu
    have hh := (he u hv).lt_of_ne fun he' => h ⟨u,hv,he'⟩
    exact (isOpen_lt (continuous_snd.inner (continuous_const (y:=y))) H.level_continuous
      ).eventually_mem (x:=(s,u)) hh
  obtain ⟨r,hr,hl⟩ := ((show ∀ᶠ r in 𝓝[<] s, r ∈ Ioo a s from Ioo_mem_nhdsLT ht).and
    (hn.filter_mono nhdsWithin_le_nhds)).exists
  exact (hr.2.not_ge (hm (show r ∈ S from ⟨⟨hr.1.le,hr.2.le.trans hs.2⟩,fun u hu =>
    (hl _ (mem_sphere_zero_iff_norm.mpr hu)).le⟩))).elim

omit [FiniteDimensional ℝ X] in
theorem entry (H : Pair K L) (hn : gap K L N.pole ≤ 0)
    (ha : a ∈ Ioo (0:ℝ) 1) (hb : b < 1) (hab : a ≤ b)
    (hy : y ∈ stage K L b) (h₀ : y ∉ stage K L a) (hi : y ∈ interior L) :
    ∃ s ∈ Ioc a b, ∃ x ∈ N.domain K L s, N.position K L (s,x) = y := by
  obtain ⟨s,hs,u,hu,he⟩ := H.first_time ha hb hab hy h₀
  have hp := H.speed_positive hu (hs.2.trans_lt hb) (he.symm ▸ hy.1)
  have hne : u ≠ N.pole := fun h => hp.not_ge (h.symm ▸ hn)
  have he' : point K L s (N.u (N.proj u)) = y := by rw [N.inverse_unit u hu hne,he]
  exact ⟨s,hs,N.proj u,sub_pos.mpr ((Gauge.inside H.second).mp (he'.symm ▸ hi)),he'⟩

end Pair

end NormalChart
end Paper
end
