module

public import Paper.Round
public import Mathlib.Topology.MetricSpace.Closeds

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {K L D : Set X} {μ : Measure X} [μ.IsAddHaarMeasure]

local notation "d" => Module.finrank ℝ X

open TopologicalSpace Metric SupportSets
namespace Selection
variable {A B : ℕ → NonemptyCompacts X} {P Q : NonemptyCompacts X}

/-! ## Blaschke selection and the geometric properties of the limit -/

section geometry
omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]

omit [InnerProductSpace ℝ X] in
theorem blaschke (hc : IsCompact D) (ha : ∀ n, (A n : Set X) ⊆ D)
    (hb : ∀ n, (B n : Set X) ⊆ D) :
    ∃ (P Q : NonemptyCompacts X) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (A ∘ φ) atTop (𝓝 P) ∧ Tendsto (B ∘ φ) atTop (𝓝 Q) := by
  have h := NonemptyCompacts.isCompact_subsets_of_isCompact hc
  obtain ⟨⟨P,Q⟩,_,φ,hφ,ht⟩ := (h.prod h).tendsto_subseq (x:=fun n => (A n,B n))
    (fun n => ⟨ha n,hb n⟩)
  exact ⟨P,Q,φ,hφ,ht.fst_nhds,ht.snd_nhds⟩

omit [InnerProductSpace ℝ X] in
theorem point_dist {x : ℕ → X} {z : X} (ha : Tendsto A atTop (𝓝 P))
    (hx : Tendsto x atTop (𝓝 z)) :
    Tendsto (fun n => infDist (x n) (A n)) atTop (𝓝 (infDist z P)) := by
  have hc : Continuous (fun p : X × NonemptyCompacts X => infDist p.1 p.2) :=
    NonemptyCompacts.lipschitz_infDist.continuous
  have ht := (hc.tendsto (z,P)).comp (hx.prodMk_nhds ha)
  exact ht

omit [InnerProductSpace ℝ X] in
theorem approximate (ha : Tendsto A atTop (𝓝 P)) {z : X} (hz : z ∈ (P : Set X)) :
    ∃ x : ℕ → X, (∀ n, x n ∈ (A n : Set X)) ∧ Tendsto x atTop (𝓝 z) := by
  choose x hx he using fun n => (A n).isCompact.exists_infDist_eq_dist (A n).nonempty z
  refine ⟨x,hx,tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have ht := point_dist ha (tendsto_const_nhds (x:=z))
  rw [infDist_zero_of_mem hz] at ht
  exact ht.congr fun n => (he n).trans (dist_comm _ _)

omit [InnerProductSpace ℝ X] in
theorem limit_mem (ha : Tendsto A atTop (𝓝 P)) {x : ℕ → X} {z : X}
    (hx : Tendsto x atTop (𝓝 z)) (hm : ∀ n, x n ∈ (A n : Set X)) : z ∈ (P : Set X) := by
  apply (P.isCompact.isClosed.mem_iff_infDist_zero P.nonempty).mpr
  exact tendsto_nhds_unique_of_eventuallyEq (point_dist ha hx) tendsto_const_nhds
    (Eventually.of_forall fun n => infDist_zero_of_mem (hm n))

theorem convex (ha : Tendsto A atTop (𝓝 P)) (hc : ∀ n, Convex ℝ (A n : Set X)) :
    Convex ℝ (P : Set X) := by
  intro x hx y hy a b hu hv huv
  obtain ⟨u,hu',htu⟩ := approximate ha hx
  obtain ⟨v,hv',htv⟩ := approximate ha hy
  exact limit_mem ha ((htu.const_smul a).add (htv.const_smul b))
    (fun n => hc n (hu' n) (hv' n) hu hv huv)

theorem invariant {N : ℕ} [NeZero N] {U : Rotation X N} (ha : Tendsto A atTop (𝓝 P))
    (hu : ∀ n, U.Invariant (A n)) : U.Invariant (P : Set X) := by
  intro i
  let f := NonemptyCompacts.map (U.move i) (U.move i).continuous
  have he : f P = P :=
    tendsto_nhds_unique_of_eventuallyEq ((U.move i).continuous.nonemptyCompacts_map.continuousAt.tendsto.comp ha)
      ha (Eventually.of_forall fun n => NonemptyCompacts.ext (hu n i))
  exact congrArg (fun S : NonemptyCompacts X => (S : Set X)) he

def sum (P Q : NonemptyCompacts X) : NonemptyCompacts X :=
  NonemptyCompacts.map (fun p : X × X => p.1 + p.2)
    (continuous_fst.add continuous_snd) (P ×ˢ Q)

omit [InnerProductSpace ℝ X] in
theorem sum_coe (P Q : NonemptyCompacts X) :
    (sum P Q : Set X) = (P : Set X) + (Q : Set X) := by
  rw [sum,NonemptyCompacts.coe_map,NonemptyCompacts.coe_prod,image_prod]
  rfl

omit [InnerProductSpace ℝ X] in
theorem sum_limit (ha : Tendsto A atTop (𝓝 P)) (hb : Tendsto B atTop (𝓝 Q)) :
    Tendsto (fun n => sum (A n) (B n)) atTop (𝓝 (sum P Q)) := by
  have h : Continuous (fun p : NonemptyCompacts X × NonemptyCompacts X => sum p.1 p.2) :=
    (continuous_fst.add continuous_snd).nonemptyCompacts_map.comp NonemptyCompacts.continuous_prod
  exact h.continuousAt.tendsto.comp (ha.prodMk_nhds hb)

omit [InnerProductSpace ℝ X] in
theorem outside (ha : Tendsto A atTop (𝓝 P)) {z : X} (hz : z ∉ (P : Set X)) :
    ∀ᶠ n in atTop, z ∉ (A n : Set X) := by
  have he : (P : Set X) ⊆ ({z} : Set X)ᶜ := by simpa
  filter_upwards [ha.eventually
    ((NonemptyCompacts.isOpen_subsets_of_isOpen isClosed_singleton.isOpen_compl).mem_nhds he)]
    with n hn
  exact fun hm => hn hm rfl

end geometry

omit [MeasurableSpace X] [BorelSpace X] in
theorem ball_transfer {r : ℝ} {z : X} (hQ : Solid (Q : Set X)) (hr : 0 < r)
    (hs : closedBall z r ⊆ (P : Set X)) (hn : dist Q P < r) : z ∈ (Q : Set X) := by
  rw [(represents_solid hQ).eq_window]
  intro u
  obtain ⟨w,hw,he⟩ := (ball_window (X:=X)).attains u
  rw [ball_height] at he
  have hm : z + r • w ∈ (P : Set X) := by
    apply hs
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.mp hw)
  obtain ⟨v,hv,h⟩ := exists_dist_lt_of_hausdorffDist_lt' (s:=(Q : Set X)) hm hn
    (hausdorffEDist_ne_top_of_nonempty_of_bounded Q.nonempty P.nonempty
      Q.isCompact.isBounded P.isCompact.isBounded)
  rw [dist_comm,dist_eq_norm] at h
  have hb := (real_inner_le_norm u (z + r • w - v)).trans
    (mul_le_mul_of_nonneg_left h.le (norm_nonneg _))
  rw [inner_sub_right,inner_add_right,real_inner_smul_right,he] at hb
  exact (show ⟪u,z⟫ ≤ ⟪u,v⟫ by linarith).trans (hQ.le _ hv)

omit [MeasurableSpace X] [BorelSpace X] in
theorem inside (ha : Tendsto A atTop (𝓝 P)) (hc : ∀ n, Solid (A n : Set X))
    {z : X} (hz : z ∈ interior (P : Set X)) :
    ∀ᶠ n in atTop, z ∈ (A n : Set X) := by
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  exact (Metric.tendsto_nhds.mp ha r hr).mono fun n hn => ball_transfer (hc n) hr hs hn

omit [MeasurableSpace X] [BorelSpace X] in
theorem inside_compact (ha : Tendsto A atTop (𝓝 P)) (hc : ∀ n, Solid (A n : Set X))
    (hk : IsCompact K) (hi : K ⊆ interior (P : Set X)) :
    ∀ᶠ n in atTop, K ⊆ interior (A n : Set X) := by
  obtain ⟨δ,hd,hδ⟩ := hk.exists_cthickening_subset_open isOpen_interior hi
  filter_upwards [Metric.tendsto_nhds.mp ha _ (half_pos hd)] with n hn
  intro x hx
  apply mem_interior_iff_mem_nhds.mpr
  refine mem_of_superset (closedBall_mem_nhds x (half_pos hd)) fun y hy =>
    ball_transfer (hc n) (half_pos hd) ?_ hn
  intro z hz
  apply interior_subset (hδ (closedBall_subset_cthickening hx δ ?_))
  exact mem_closedBall.mpr ((dist_triangle z y x).trans
    ((add_le_add (mem_closedBall.mp hz) (mem_closedBall.mp hy)).trans_eq (add_halves δ)))

end Selection

end Paper
end
