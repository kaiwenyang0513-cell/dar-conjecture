module

public import Paper.NormalMinimum
public import Paper.Blend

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

/-! ## Supporting half-spaces with a separate time in each direction -/

def level (K L : Set Y) (s : ℝ) (u : Y) := (1-s)*ht K u + s*ht L u

def cut (K L : Set Y) (F : Y → ℝ) :=
  {y ∈ L | ∀ u : Y, ‖u‖ = 1 → ⟪u,y⟫ ≤ level K L (F u) u}

def stage (K L : Set Y) (t : ℝ) := cut K L (fun _ => t)

omit [FiniteDimensional ℝ Y] [Nontrivial Y] in
theorem level_diff (K L : Set Y) (s t : ℝ) (u : Y) :
    level K L t u - level K L s u = (t-s)*gap K L u := by
  unfold level gap
  ring

namespace Pair
omit [Nontrivial Y]
omit [FiniteDimensional ℝ Y] in
theorem smooth_blend (H : Pair K L) (ht : t ∈ Ioo (0:ℝ) 1) :
    SmoothBody (blend K L t) :=
  (H.left.smul (sub_pos.mpr ht.2)).add (H.right.smul ht.1)

theorem point_face (H : Pair K L) (ht : t ∈ Icc (0:ℝ) 1) (hu : ‖u‖ = 1) :
    point K L t u ∈ face (blend K L t) u := by
  have hn := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  refine ⟨add_mem_add (smul_mem_smul_set (H.left.contact_mem hn).1)
    (smul_mem_smul_set (H.right.contact_mem hn).1),?_⟩
  rw [H.point_pairing hn,blend_height H.first H.second ht]

theorem stage_iff (H : Pair K L) (ht : t ∈ Icc (0:ℝ) 1) :
    y ∈ stage K L t ↔ y ∈ L ∧ y ∈ blend K L t := by
  refine ⟨fun h => ⟨h.1,?_⟩,fun h => ⟨h.1,fun w _ => ?_⟩⟩
  · rw [← (Test.zeroTest Y).body (blend_window H.first H.second ht)]
    intro i
    change ⟪i.val,y⟫ ≤ ConvexVol.Caps.ht (blend K L t) i.val
    rw [blend_height H.first H.second ht]
    exact h.2 _ (mem_sphere_zero_iff_norm.mp i.property)
  have he := (blend_window H.first H.second ht).toSolid.le w h.2
  rw [blend_height H.first H.second ht] at he
  exact he

theorem point_strict (H : Pair K L) (ht : t ∈ Ioo (0:ℝ) 1)
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (hne : u ≠ w) :
    ⟪w,point K L t u⟫ < level K L t w := by
  have h := H.smooth_blend ht
  have h₁ := H.point_face (Ioo_subset_Icc_self ht) hu
  have he : ConvexVol.Caps.ht (blend K L t) w = level K L t w :=
    blend_height H.first H.second (Ioo_subset_Icc_self ht) w
  rw [← he]
  obtain ⟨r,hr⟩ := h.padded
  exact (h.toSolid.le w h₁.1).lt_of_ne fun h₂ =>
    hne (hr.unique h.toSolid hu hw h₁ ⟨h₁.1,h₂⟩)

omit [FiniteDimensional ℝ Y] in
theorem cut_compact (H : Pair K L) (F : Y → ℝ) : IsCompact (cut K L F) := by
  refine H.second.compact.of_isClosed_subset ?_ fun _ h => h.1
  change IsClosed (L ∩ {y | ∀ u : Y, ‖u‖ = 1 → ⟪u,y⟫ ≤ level K L (F u) u})
  simp only [ofPred_forall]
  exact H.second.compact.isClosed.inter (isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_le (continuous_const.inner continuous_id) continuous_const)

omit [FiniteDimensional ℝ Y] in
theorem cut_mono (H : Pair K L) (h : ∀ u : Y, ‖u‖ = 1 → F u ≤ G u)
    (hg : ∀ u : Y, ‖u‖ = 1 → G u ≤ 1) :
    cut K L F ⊆ cut K L G := by
  intro y hy
  refine ⟨hy.1,fun u hu => ?_⟩
  rcases le_total 0 (gap K L u) with hp|hp
  · refine (hy.2 u hu).trans (sub_nonneg.mp ?_)
    rw [level_diff]
    exact mul_nonneg (sub_nonneg.mpr (h _ hu)) hp
  refine (H.second.toSolid.le u hy.1).trans ?_
  have hh := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hg u hu)) hp
  unfold level
  unfold gap at hh
  linarith

theorem stage_step (H : Pair K L) (hs : s ∈ Ico (0:ℝ) 1) (hu : ‖u‖ = 1)
    (hy : point K L s u ∈ L) (hle : t < s) : point K L s u ∉ stage K L t := by
  intro h
  have hh := h.2 u hu
  have hp := H.speed_positive hu hs.2 hy
  have he : ⟪u,point K L s u⟫ = level K L s u :=
    H.point_pairing (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)) _
  exact (sub_pos.mp ((level_diff K L t s u).trans_gt (mul_pos (sub_pos.mpr hle) hp))).not_ge
    (he ▸ hh)

end Pair

end NormalChart
end Paper
end
