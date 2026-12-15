module

public import Paper.Blaschke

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

/-! ## Continuity of volumes along the selected sequence

No interior is assumed for the limit. The frontier is null even when
the limiting compact convex set has lower dimension.
-/

open Energy

omit [MeasurableSpace X] [BorelSpace X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] in
theorem bounded (ha : Tendsto A atTop (𝓝 P)) :
    ∃ D : Set X, IsCompact D ∧ ∀ n, (A n : Set X) ⊆ D := by
  refine ⟨_,NonemptyCompacts.isCompact_biUnion_coe_of_isCompact ha.isCompact_insert_range,?_⟩
  intro n
  exact fun _ hx => mem_iUnion₂.mpr ⟨A n,mem_insert_of_mem P (mem_range_self n),hx⟩

theorem membership (ha : Tendsto A atTop (𝓝 P)) (hc : ∀ n, Solid (A n : Set X)) :
    ∀ᵐ x ∂volume, ∀ᶠ n in atTop, x ∈ (A n : Set X) ↔ x ∈ (P : Set X) := by
  have hm : ∀ᵐ x ∂volume, x ∉ frontier (P : Set X) := by
    simpa only [ae_iff,not_not,ofPred_mem_eq] using
      (convex ha (fun n => (hc n).convex)).addHaar_frontier volume
  filter_upwards [hm] with x hx
  by_cases h : x ∈ (P : Set X)
  · have hi : x ∈ interior (P : Set X) := by_contra (fun hn => hx ⟨subset_closure h,hn⟩)
    filter_upwards [inside ha hc hi] with n hn
    exact iff_of_true hn h
  filter_upwards [outside ha h] with n hn
  exact iff_of_false hn h

theorem volume_limit {V : ℕ → Set X} (hD : IsCompact D) (hK : IsCompact K)
    (hv : ∀ n, IsCompact (V n)) (hs : ∀ n, V n ⊆ D)
    (hm : ∀ᵐ x ∂volume, ∀ᶠ n in atTop, x ∈ V n ↔ x ∈ K) :
    Tendsto (fun n => volume.real (V n)) atTop (𝓝 (volume.real K)) := by
  have hi : Integrable (mark D) volume :=
    (integrable_indicator_iff hD.measurableSet).mpr
      (continuous_const.continuousOn.integrableOn_compact hD)
  have hb (n : ℕ) : ∀ᵐ x ∂volume, ‖mark (V n) x‖ ≤ mark D x := by
    refine Eventually.of_forall fun x => ?_
    by_cases h : x ∈ V n
    · rw [mark,mark,indicator_of_mem h,indicator_of_mem (hs n h),norm_one]
    rw [mark,indicator_of_notMem h,norm_zero]
    exact indicator_nonneg (fun _ _ => zero_le_one) _
  have ht : ∀ᵐ x ∂volume, Tendsto (fun n => mark (V n) x) atTop (𝓝 (mark K x)) := by
    filter_upwards [hm] with x hx
    apply EventuallyEq.tendsto
    filter_upwards [hx] with n hn
    by_cases h : x ∈ K
    · rw [mark,mark,indicator_of_mem h,indicator_of_mem (hn.mpr h)]
    rw [mark,mark,indicator_of_notMem h,indicator_of_notMem (mt hn.mp h)]
  have he {U : Set X} (hu : IsCompact U) : (∫ x, mark U x) = volume.real U := by
    rw [mark,integral_indicator hu.measurableSet,setIntegral_const,smul_eq_mul,mul_one]
  have ht' := tendsto_integral_of_dominated_convergence (F:=fun n => mark (V n)) (mark D)
    (fun n => (measurable_const.indicator (hv n).measurableSet).aestronglyMeasurable) hi hb ht
  simpa only [he hK,he (hv _)] using ht'

theorem volume_convex (ha : Tendsto A atTop (𝓝 P)) (hc : ∀ n, Solid (A n : Set X)) :
    Tendsto (fun n => volume.real (A n : Set X)) atTop (𝓝 (volume.real (P : Set X))) := by
  obtain ⟨D,hD,hs⟩ := bounded ha
  exact volume_limit hD P.isCompact (fun n => (A n).isCompact) hs (membership ha hc)

theorem volume_inter (ha : Tendsto A atTop (𝓝 P)) (hb : Tendsto B atTop (𝓝 Q))
    (hc : ∀ n, Solid (A n : Set X)) (hd : ∀ n, Solid (B n : Set X)) :
    Tendsto (fun n => volume.real ((A n : Set X) ∩ B n)) atTop
      (𝓝 (volume.real ((P : Set X) ∩ Q))) := by
  obtain ⟨D,hD,hs⟩ := bounded ha
  refine volume_limit hD (P.isCompact.inter Q.isCompact)
    (fun n => (A n).isCompact.inter (B n).isCompact)
    (fun n => inter_subset_left.trans (hs n)) ?_
  filter_upwards [membership ha hc,membership hb hd] with x hx hy
  filter_upwards [hx,hy] with n hn hn'
  exact and_congr hn hn'

theorem solid (ha : Tendsto A atTop (𝓝 P)) (hc : ∀ n, Solid (A n : Set X))
    {m : ℝ} (hm : 0 < m) (hl : ∀ n, m ≤ volume.real (A n : Set X)) : Solid (P : Set X) :=
  solid_of_pos P.isCompact (convex ha fun n => (hc n).convex)
    (hm.trans_le (ge_of_tendsto' (volume_convex ha hc) hl))

end Selection

end Paper
end
