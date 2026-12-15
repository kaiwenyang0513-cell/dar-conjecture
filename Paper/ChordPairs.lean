module

public import Paper.ChordIntegral

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Chords
open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {U : Set E} {x y z v : E} {f g : E → ℝ≥0∞} {s t δ : ℝ}

/-! ## Removing the compact cutoff along chords of an open convex domain -/

omit [MeasurableSpace E] [BorelSpace E] in
theorem cover (ho : IsOpen U) :
    ∃ K : ℕ → Set E, (∀ n, IsCompact (K n) ∧ K n ⊆ U) ∧
      ∀ S : Set E, IsCompact S → S ⊆ U → ∃ n, S ⊆ K n := by
  have := ho.locallyCompactSpace
  let L := CompactExhaustion.choice U
  refine ⟨fun n => Subtype.val '' L n,fun n => ⟨(L.isCompact n).image continuous_subtype_val,?_⟩,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  intro S hs hi
  have he : (Subtype.val : U → E) '' (Subtype.val ⁻¹' S) = S :=
    image_preimage_eq_of_subset (by rwa [Subtype.range_val])
  have hd : IsCompact ((Subtype.val : U → E) ⁻¹' S) :=
    Subtype.isCompact_iff.mpr (by rwa [he])
  obtain ⟨n,hn⟩ := L.exists_superset_of_isCompact hd
  exact ⟨n,he.symm.subset.trans (image_mono hn)⟩

theorem local_pairs (ho : IsOpen U) (hu : Convex ℝ U) (hf : Measurable f)
    (hi : ∀ S : Set E, IsCompact S → S ⊆ U → (∫⁻ x in S, f x ∂μ) ≠ ⊤) :
    ∀ᵐ x ∂μ.restrict U, f x ≠ ⊤ ∧
      ∀ᵐ y ∂μ.restrict U, f y ≠ ⊤ ∧ trace f x (y-x) ≠ ⊤ := by
  obtain ⟨K,hk,h⟩ := cover ho
  have hm (n) := (hk n).1.measurableSet
  have hb (n) : (∫⁻ x, (K n).indicator f x ∂μ) ≠ ⊤ := by
    rw [lintegral_indicator (hm n)]
    exact hi _ (hk n).1 (hk n).2
  have hg : ∀ᵐ x ∂μ.restrict U, f x ≠ ⊤ := by
    filter_upwards [ae_restrict_mem ho.measurableSet,
      ae_restrict_of_ae (ae_all_iff.mpr fun n => ae_lt_top (hf.indicator (hm n)) (hb n))]
      with x hx hh
    obtain ⟨n,hn⟩ := h {x} isCompact_singleton (singleton_subset_iff.mpr hx)
    exact (indicator_of_mem (hn (mem_singleton x)) f).symm.trans_ne (hh n).ne
  have ht (n : ℕ) := pairs (hf.indicator (hm n)) (hb n)
  filter_upwards [hg,ae_restrict_mem ho.measurableSet,ae_restrict_of_ae (ae_all_iff.mpr ht)]
    with x hx hu' ha
  refine ⟨hx,?_⟩
  filter_upwards [hg,ae_restrict_mem ho.measurableSet,ae_restrict_of_ae (ae_all_iff.mpr ha)]
    with y hy hv hh
  refine ⟨hy,?_⟩
  have hc : IsCompact (segment ℝ x y) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨n,hn⟩ := h _ hc (hu.segment_subset hu' hv)
  rw [segment_eq_image'] at hn
  have he : trace f x (y-x) = trace ((K n).indicator f) x (y-x) := by
    apply setLIntegral_congr_fun measurableSet_Ioc
    intro t ht'
    exact (indicator_of_mem (hn ⟨t,Ioc_subset_Icc_self ht',rfl⟩) f).symm
  exact he.trans_ne (hh n)

end Chords
end Paper
end
