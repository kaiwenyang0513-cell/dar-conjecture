module

public import Paper.Statement
public import Paper.Foundation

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

/-! Basic conventions and the two overlaps. -/

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem Body.solid (hk : Body K) : Solid K := ⟨hk.1,hk.2.1,hk.2.2⟩

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem Based.window (hk : Based K) : Window K :=
  ⟨⟨hk.1,hk.2.1,⟨0,hk.2.2⟩⟩,hk.2.2⟩

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem bodyOfSolid (hk : Solid K) : Body K := ⟨hk.compact,hk.convex,hk.full⟩

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem basedOfWindow (hk : Window K) : Based K := ⟨hk.compact,hk.convex,hk.zero⟩

omit [FiniteDimensional ℝ X] [BorelSpace X] in
theorem zero_center_iff (μ : Measure X) [μ.IsAddHaarMeasure] (hk : Solid K) :
    center μ K = 0 ↔ (∫ x in K, x ∂μ) = (0 : X) := by
  rw [center,setAverage_eq]
  exact smul_eq_zero.trans (or_iff_right (inv_ne_zero (hk.pos μ).ne'))

theorem psi_eq_volume_iff (μ : Measure X) [μ.IsAddHaarMeasure] (hk : Window K) :
    psi μ K = μ.real K ↔ center μ K = 0 := by
  rw [zero_center_iff μ hk.toSolid]
  exact ⟨fun h => (hk.centered h).mean, at_zero hk.compact⟩

theorem alignment (μ : Measure X) [μ.IsAddHaarMeasure] (hk : Solid K) :
    Centered μ (align μ K) := by
  let c := -Paper.center μ K
  have hz : (0:X) ∈ interior (c +ᵥ K) := by
    rw [interior_vadd]
    exact mem_vadd_set.mpr ⟨_,Tilt.centroid μ hk, neg_add_cancel _⟩
  refine ⟨⟨⟨hk.compact.vadd c,hk.convex.vadd c,⟨0,hz⟩⟩,hz⟩,?_⟩
  have hi : Integrable (fun x => x) (μ.restrict K) :=
    continuous_id.continuousOn.integrableOn_compact hk.compact
  have hj : Integrable (fun _ => c) (μ.restrict K) :=
    continuous_const.continuousOn.integrableOn_compact hk.compact
  have he : (∫ x in c +ᵥ K, x ∂μ) = ∫ x in K, c + x ∂μ :=
    (measurePreserving_add_left μ c).setIntegral_image_emb
      (MeasurableEquiv.addLeft c).measurableEmbedding (fun x => x) K
  change (∫ x in c +ᵥ K, x ∂μ) = 0
  rw [he,integral_add hj hi,setIntegral_const]
  unfold c Paper.center
  rw [smul_neg,setAverage_eq,smul_inv_smul₀ (hk.pos μ).ne',neg_add_cancel]

omit [FiniteDimensional ℝ X] in
theorem aligned_volume (μ : Measure X) [μ.IsAddHaarMeasure] (K : Set X) :
    μ.real (align μ K) = μ.real K := vol_translate μ K _

omit [FiniteDimensional ℝ X] in
theorem aligned_sum_volume (μ : Measure X) [μ.IsAddHaarMeasure] (K L : Set X) :
    μ.real (align μ K + align μ L) = μ.real (K+L) := by
  rw [align,align,translate_sum,vol_translate]

theorem aligned_max (μ : Measure X) [μ.IsAddHaarMeasure] (hk : Solid K) (hl : Solid L) :
    0 < alignedOverlap μ K L ∧ alignedOverlap μ K L ≤ overlap μ K L ∧
    IsGreatest (range (fun z : X => μ.real (K ∩ (z +ᵥ L)))) (overlap μ K L) := by
  have h₁ := (alignment μ hk).toWindow
  have h₂ := (alignment μ hl).toWindow
  have hb : BddAbove (range (fun z : X => μ.real (K ∩ (z +ᵥ L)))) :=
    ⟨μ.real K,forall_mem_range.mpr fun _ => measureReal_mono inter_subset_left hk.compact.measure_lt_top.ne⟩
  refine ⟨(h₁.inter h₂).pos μ,?_,maximum μ hk hl,forall_mem_range.mpr fun z => le_ciSup hb z⟩
  exact (inter_le_overlap μ h₁.compact _).trans_eq (overlap_translate μ K L _ _)

end Paper
end
