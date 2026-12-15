module

public import Paper.UniformCylinder

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Barrier
open Bochner Real
open scoped ContDiff
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X}
    {h : X → ℝ} {x v : X} {s t ε : ℝ}
variable {K : Set X} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : ℝ × X → Y} {u w : ℝ × X → ℝ}

/-! ## Strict outward motion and stationary boundary patches -/

structure Outward (K : Set X) (u w : ℝ × X → ℝ) : Prop where
  start : ∀ x, u (0,x) = w (0,x)
  source : ∀ x ∈ K, ContDiffAt ℝ 1 u (0,x)
  target : ∀ x ∈ K, ContDiffAt ℝ 1 w (0,x)
  edge : ∀ x ∈ K, u (0,x) = 0 →
    w =ᶠ[𝓝 ((0:ℝ),x)] u ∨ speed w (0,x) < speed u (0,x)

theorem locally_decreasing (hw : ContDiffAt ℝ 1 w (0,x)) (hd : speed w (0,x) < 0) :
    ∀ᶠ z in 𝓝 ((0:ℝ),x), 0 < z.1 → w z ≤ w (0,z.2) := by
  have hh := (hw.eventually (by simp)).and ((speed_cont hw).eventually (gt_mem_nhds hd))
  rw [nhds_prod_eq,eventually_prod_iff] at hh
  obtain ⟨p,hp,q,hq,he⟩ := hh
  obtain ⟨l,b,hl,hb⟩ := mem_nhds_iff_exists_Ioo_subset.mp hp
  filter_upwards [prod_mem_nhds (Ioo_mem_nhds hl.1 hl.2) hq] with z hz hs
  have ha (t : ℝ) (ht : t ∈ Icc 0 z.1) :
      DifferentiableAt ℝ (fun r => w (r,z.2)) t ∧
      deriv (fun r => w (r,z.2)) t ≤ 0 := by
    have hu := he (hb ⟨hl.1.trans_le ht.1,ht.2.trans_lt hz.1.2⟩) hz.2
    have hv := time_derivative (hu.1.differentiableAt one_ne_zero)
    exact ⟨hv.differentiableAt,hv.deriv.le.trans (le_of_lt hu.2)⟩
  exact antitoneOn_of_deriv_nonpos (convex_Icc _ _) (f:=fun r => w (r,z.2))
    (fun t h => (ha t h).1.continuousAt.continuousWithinAt)
    (fun t h => (ha t (interior_subset h)).1.differentiableWithinAt)
    (fun t h => (ha t (interior_subset h)).2)
    (left_mem_Icc.mpr hs.le) (right_mem_Icc.mpr hs.le) hs.le

theorem Outward.decrease (H : Outward K u w) (hx : x ∈ K) (hh : u (0,x) = 0) :
    ∀ᶠ z in 𝓝 ((0:ℝ),x), 0 < z.1 → w z ≤ u z := by
  rcases H.edge _ hx hh with he|he
  · exact he.mono fun _ h _ => h.le
  have hu := H.source x hx
  have hw := H.target x hx
  have hd : speed (w-u) (0,x) < 0 := by
    rw [speed,part,fderiv_sub (hw.differentiableAt one_ne_zero)
      (hu.differentiableAt one_ne_zero),_root_.sub_apply]
    exact sub_neg.mpr he
  filter_upwards [locally_decreasing (hw.sub hu) hd] with z hz hs
  have h := hz hs
  rw [H.start,sub_self] at h
  exact sub_nonpos.mp h

theorem Outward.band (H : Outward K u w) (hk : IsCompact K) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x ∈ K,
      c < u (s,x) ∨ w (s,x) ≤ u (s,x) ∨ w (s,x) < 0 := by
  let P := fun c s x => 0 < s → c < u (s,x) ∨ w (s,x) ≤ u (s,x) ∨ w (s,x) < 0
  have hi (x : X) (hx : x ∈ K) :
      ∀ᶠ z in 𝓝 (((0:ℝ),(0:ℝ)),x), P z.1.1 z.1.2 z.2 := by
    let G : (ℝ × ℝ) × X → ℝ × X := fun z => (z.1.2,z.2)
    have hg : ContinuousAt G (((0:ℝ),(0:ℝ)),x) :=
      (continuous_fst.snd.prodMk continuous_snd).continuousAt
    rcases lt_trichotomy 0 (u (0,x)) with h|h|h
    · have hf : ContinuousAt (fun z => u (G z) - z.1.1) (((0:ℝ),(0:ℝ)),x) :=
        ((H.source x hx).continuousAt.comp (f:=G) (x:=((0,0),x)) hg).sub continuous_fst.fst.continuousAt
      filter_upwards [hf.eventually (lt_mem_nhds (show 0 < u (G ((0,0),x)) - 0 by
        simpa [G] using h))] with z hz _
      exact .inl (sub_pos.mp hz)
    · filter_upwards [hg.eventually (H.decrease hx h.symm)] with z hz hs
      exact .inr (.inl (hz hs))
    have ht : w (0,x) < 0 := (H.start x).symm.trans_lt h
    filter_upwards [hg.eventually ((H.target x hx).continuousAt.eventually
      (gt_mem_nhds ht))] with z hz _
    exact .inr (.inr hz)
  obtain ⟨c,hc,hh⟩ := tube_const hk hi
  refine ⟨c,hc,?_⟩
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs ht x hx
  exact hs x hx ht

end Barrier
end Paper
end
