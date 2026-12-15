module

public import Paper.MatrixConvergence

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Sections
open TopologicalSpace
variable {Y : Type*} [NormedAddCommGroup Y] [MeasurableSpace Y] [BorelSpace Y] {O : Set Y}
namespace InnerLimit

/-! ## Exhaustion by the directed net of compact subsets

The same index set works simultaneously for all finite measures.
No common null set for an uncountable family is used here. -/

def part (C : Compacts O) := Subtype.val '' (C : Set O)

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem compact (C : Compacts O) : IsCompact (part C) :=
  C.isCompact.image continuous_subtype_val

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem subset (C : Compacts O) : part C ⊆ O := by
  rintro _ ⟨x,_,rfl⟩
  exact x.property

variable {ν : Measure Y} [ν.InnerRegularCompactLTTop]

theorem rest (ho : MeasurableSet O) (hv : ν O ≠ ∞) :
    Tendsto (fun C : Compacts O => ν (O \ part C)) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε he
  obtain ⟨K,hk,hc,hv⟩ := ho.exists_isCompact_sdiff_lt hv he.ne'
  have he' : Subtype.val '' ((Subtype.val : O → Y) ⁻¹' K) = K :=
    image_preimage_eq_of_subset (by rwa [Subtype.range_coe])
  let B : Compacts O := ⟨Subtype.val ⁻¹' K,IsInducing.subtypeVal.isCompact_iff.mpr (by rwa [he'])⟩
  filter_upwards [eventually_ge_atTop B] with C hC
  have hm : K ⊆ part C := (show part B = K from he').symm.subset.trans (image_mono hC)
  exact (measure_mono (sdiff_subset_sdiff Subset.rfl hm)).trans hv.le

theorem integral {f : Y → ℝ} (ho : MeasurableSet O) (hv : ν O ≠ ∞)
    (hf : IntegrableOn f O ν) :
    Tendsto (fun C : Compacts O => ∫ y in part C, f y ∂ν)
      atTop (𝓝 (∫ y in O, f y ∂ν)) := by
  have hm : Tendsto ((ν.restrict O) ∘ (fun C : Compacts O => O \ part C)) atTop (𝓝 0) := by
    apply (rest ho hv).congr
    intro C
    rw [Function.comp_apply,Measure.restrict_apply' ho,inter_eq_left.mpr sdiff_subset]
  have h₀ := (show Integrable f (ν.restrict O) from hf).tendsto_setIntegral_nhds_zero hm
  have hh := (tendsto_const_nhds (x:=(∫ y in O, f y ∂ν))).sub h₀
  rw [sub_zero] at hh
  apply hh.congr
  intro C
  rw [Measure.restrict_restrict' ho,inter_eq_left.mpr sdiff_subset,
    setIntegral_sdiff (compact C).measurableSet hf (subset C),sub_sub_cancel]

end InnerLimit

end Sections
end Paper
end
