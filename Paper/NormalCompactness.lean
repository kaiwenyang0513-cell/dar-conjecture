module

public import Paper.RegularContact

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

/-! ## Uniform separation from the pole of the normal chart -/

def height (K L : Set Y) (p : ℝ × Y) := 1 - rate L (point K L p.1 p.2)
def region (N : NormalChart X Y I) (K L : Set Y) (s : ℝ) :=
  {x | s ≤ gap K L (N.u x)}

omit [Nontrivial Y] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem Pair.gap_continuous (H : Pair K L) : Continuous (gap K L) :=
  H.second.continuous.sub H.first.continuous

omit [Nontrivial Y] [FiniteDimensional ℝ X] in
theorem Pair.height_continuous (H : Pair K L) {p : ℝ × Y} (hp : ‖p.2‖ = 1) :
    ContinuousAt (height K L) p :=
  continuousAt_const.sub ((rate_continuous H.second).continuousAt.comp
    (H.point_smooth (norm_ne_zero_iff.mp (hp.trans_ne one_ne_zero)) p.1).continuousAt)

omit [FiniteDimensional ℝ X] in
theorem Pair.margin (H : Pair K L) (ha : IsCompact A) (hi : A ⊆ Ico (0:ℝ) 1) :
    ∃ s : ℝ, 0 < s ∧ ∀ t ∈ A, ∀ u : Y, ‖u‖ = 1 →
      -s ≤ height K L (t,u) → s < gap K L u := by
  let T := A ×ˢ sphere (0:Y) 1
  have hc : IsCompact T := ha.prod (isCompact_sphere _ _)
  have hm : ∀ᶠ s in 𝓝 (0:ℝ), ∀ z ∈ T, -s ≤ height K L z → s < gap K L z.2 := by
    apply Paper.Barrier.tube hc
    intro z hz
    have hu := mem_sphere_zero_iff_norm.mp hz.2
    by_cases hh : 0 ≤ height K L z
    · have hm := H.speed_positive hu (hi hz.1).2
        ((rate_iff H.second).mp (sub_nonneg.mp hh))
      have hs : ContinuousAt (fun w : ℝ × ℝ × Y => gap K L w.2.2 - w.1) (0,z) :=
        ((H.gap_continuous.comp continuous_snd.snd).sub continuous_fst).continuousAt
      filter_upwards [hs.eventually (lt_mem_nhds
        (show 0 < gap K L z.2 - 0 by simpa using hm))] with w hw _
      exact sub_pos.mp hw
    have hs : ContinuousAt (fun w : ℝ × ℝ × Y => height K L w.2+w.1) (0,z) :=
      ((H.height_continuous (p:=z) hu).comp (f:=Prod.snd) (x:=(0,z))
        continuousAt_snd).add continuousAt_fst
    filter_upwards [hs.eventually (gt_mem_nhds
      (show height K L z + 0 < 0 by simpa using not_le.mp hh))] with w hw ht
    exact False.elim ((not_le.mpr (show height K L w.2+w.1 < 0 from hw)) (neg_le_iff_add_nonneg.mp ht))
  obtain ⟨s,hs,h⟩ := ((show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin).and
    (hm.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨s,hs,fun t ht u hu => h (t,u) ⟨ht,mem_sphere_zero_iff_norm.mpr hu⟩⟩

omit [Nontrivial Y] [FiniteDimensional ℝ X] in
theorem Pair.compact_region (H : Pair K L) (hn : gap K L N.pole ≤ 0)
    (hs : 0 < s) : IsCompact (N.region K L s) := by
  let T := sphere (0:Y) 1 ∩ {u | s ≤ gap K L u}
  have hT : IsCompact T := (isCompact_sphere _ _).inter_right
    (isClosed_le continuous_const H.gap_continuous)
  have hh : ContinuousOn N.proj T := by
    intro y hy
    apply (N.proj_smooth y (mem_sphere_zero_iff_norm.mp hy.1) ?_).continuousAt.continuousWithinAt
    rintro rfl
    exact hs.not_ge (le_trans hy.2 hn)
  refine (hT.image_of_continuousOn hh).of_isClosed_subset
    (isClosed_le continuous_const (H.gap_smooth N).continuous) ?_
  exact fun x hx => ⟨N.u x,⟨mem_sphere_zero_iff_norm.mpr (N.unit x),hx⟩,N.inverse x⟩

end NormalChart
end Paper
end
