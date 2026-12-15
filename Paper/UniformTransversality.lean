module

public import Paper.NormalCompactness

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

/-! ## A common collar on the normal chart -/

omit [FiniteDimensional ℝ X]

theorem Pair.collar (H : Pair K L) (ha : IsCompact A) (hi : A ⊆ Ico (0:ℝ) 1)
    (hu : IsCompact U) (hg : ∀ x ∈ U, 0 < gap K L (N.u x)) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ A, ∀ x ∈ U, (N.chart K L).depth (t,x) ∈ Icc (-c) 0 →
      ∃ v : X, fderiv ℝ (N.chart K L).depth (t,x) (0,v) ≠ 0 := by
  let h := (N.chart K L).depth
  have hh : ∀ᶠ c in 𝓝 (0:ℝ), ∀ z ∈ A ×ˢ U, h z ∈ Icc (-c) 0 →
      ∃ v : X, fderiv ℝ h z (0,v) ≠ 0 := by
    apply Paper.Barrier.tube (ha.prod hu)
    intro z hz
    have ht := hi hz.1
    have hd : ContDiffAt ℝ ∞ h z :=
      (H.valid ⟨ht.1,ht.2.le⟩ (hg _ hz.2)).depth
    have hc : ContinuousAt (fun w : ℝ × ℝ × X => h w.2) (0,z) :=
      hd.continuousAt.comp (f:=Prod.snd) (x:=(0,z)) continuousAt_snd
    rcases lt_trichotomy (h z) 0 with e|e|e
    · have h₁ := (hc.add continuousAt_fst).eventually
        (gt_mem_nhds (show h z + 0 < 0 by simpa using e))
      filter_upwards [h₁] with w hw hw'
      exact False.elim (not_le_of_gt hw (neg_le_iff_add_nonneg.mp hw'.1))
    · obtain ⟨v,hv⟩ := H.transverse N ht e
      have h₁ : ContinuousAt (fun w : ℝ × ℝ × X => fderiv ℝ h w.2 (0,v)) (0,z) :=
        ((hd.continuousAt_fderiv (by simp)).comp (f:=Prod.snd) (x:=(0,z))
          continuousAt_snd).clm_apply continuousAt_const
      filter_upwards [h₁.eventually (eventually_ne_nhds hv)] with w hw _
      exact ⟨v,hw⟩
    filter_upwards [hc.eventually (lt_mem_nhds e)] with w hw hw'
    exact False.elim (not_le_of_gt hw hw'.2)
  obtain ⟨c,hc,he⟩ := ((show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin).and
    (hh.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨c,hc,fun t ht x hx => he (t,x) ⟨ht,hx⟩⟩

theorem Pair.normal_band (H : Pair K L) (ha : IsCompact A) (hi : A ⊆ Ico (0:ℝ) 1)
    (hn : gap K L N.pole ≤ 0) :
    ∃ U : Set X, ∃ b : ℝ, (N.chart K L).frame.model.Regular A U b := by
  obtain ⟨s,hs,hm⟩ := H.margin ha hi
  let U := N.region K L (s/2)
  have hc := H.compact_region hn (half_pos hs)
  have hg (x : X) (hx : x ∈ U) : 0 < gap K L (N.u x) := (half_pos hs).trans_le hx
  obtain ⟨c,hc',hh⟩ := H.collar ha hi hc hg
  refine ⟨U,min c s,lt_min hc' hs,hc,?_,?_,?_⟩
  · intro t ht x hx
    exact H.valid ⟨(hi ht).1,(hi ht).2.le⟩ (hg _ hx)
  · refine ⟨N.region K L s,H.compact_region hn hs,?_,?_⟩
    · intro x hx
      exact mem_interior_iff_mem_nhds.mpr
        (((H.gap_smooth N).continuous.continuousAt.eventually (lt_mem_nhds
          ((half_lt_self hs).trans_le (show s ≤ gap K L (N.u x) from hx)))).mono
            fun _ hw => le_of_lt hw)
    intro t ht x hx
    exact (hm t ht (N.u x) (N.unit x) ((neg_le_neg (min_le_right c s)).trans hx)).le
  exact fun t ht x hx hy => hh t ht x hx
    ⟨(neg_le_neg (min_le_left c s)).trans hy.1,hy.2⟩

end NormalChart
end Paper
end
