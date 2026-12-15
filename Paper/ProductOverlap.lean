module

public import Paper.ProductCenters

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

open Oblique
variable {E F : Submodule ℝ X} {U W : Set X} {b : Bool} {r : ℝ}

/-! ## Translated intersections of two complementary products -/

omit [MeasurableSpace X] [BorelSpace X] in
theorem translate_product (hc : IsCompl E F) (A : Set E) (B : Set F) (z : X) :
    z +ᵥ (join hc '' (A ×ˢ B)) =
      join hc '' ((((join hc).symm z).1 +ᵥ A) ×ˢ (((join hc).symm z).2 +ᵥ B)) := by
  let e := join hc
  ext x
  constructor
  · rintro ⟨_,⟨⟨y,w⟩,⟨hy,hw⟩,rfl⟩,rfl⟩
    refine ⟨e.symm z + (y,w),⟨vadd_mem_vadd_set hy,vadd_mem_vadd_set hw⟩,?_⟩
    rw [map_add]
    exact congrArg (· + e (y,w)) (e.apply_symm_apply z)
  rintro ⟨⟨_,_⟩,⟨⟨y,hy,rfl⟩,⟨w,hw,rfl⟩⟩,rfl⟩
  refine mem_vadd_set.mpr ⟨_,mem_image_of_mem _ (show (y,w) ∈ A ×ˢ B from ⟨hy,hw⟩),?_⟩
  change z + e (y,w) = e (e.symm z + (y,w))
  rw [map_add,e.apply_symm_apply]

theorem translated_overlap (μ : Measure X) [μ.IsAddHaarMeasure] (hc : IsCompl E F)
    (hu : Factor b E U) (hw : Factor b F W) (hr : 0 < r) (z : X) :
    μ.real ((U+r • W) ∩ (z +ᵥ (r • U+W))) ≤ μ.real (r • U+r • W) := by
  have hu' := hu.scale hr
  have hw' := hw.scale hr
  rw [← join_image hc hu.2.2.1 hw'.2.2.1,← join_image hc hu'.2.2.1 hw.2.2.1,
    translate_product,← image_inter (join hc).injective,prod_inter_prod,
    volume_product μ volume volume,volume_join μ hc hu' hw']
  apply mul_le_mul_of_nonneg_left _ (jacobian_pos _ _ _ _).le
  refine mul_le_mul ?_ (measureReal_mono inter_subset_left hw'.window.compact.measure_lt_top.ne)
    measureReal_nonneg measureReal_nonneg
  refine (measureReal_mono inter_subset_right ?_).trans_eq (vol_translate _ _ _)
  rw [measure_vadd]
  exact hu'.window.compact.measure_lt_top.ne

theorem Factor.shrink (hu : Factor b E U) (hr : r ∈ Icc (0:ℝ) 1) : r • U ⊆ U := by
  rintro _ ⟨x,hx,rfl⟩
  exact hu.2.1.smul_mem_of_zero_mem hu.zero hx hr

theorem product_inter (hc : IsCompl E F) (hu : Factor b E U) (hw : Factor b F W)
    (hr : r ∈ Ioc (0:ℝ) 1) :
    (U+r • W) ∩ (r • U+W) = r • (U+W) := by
  have hu' := hu.scale hr.1
  have hw' := hw.scale hr.1
  have h₀ : r ∈ Icc (0:ℝ) 1 := ⟨hr.1.le,hr.2⟩
  rw [← join_image hc hu.2.2.1 hw'.2.2.1,← join_image hc hu'.2.2.1 hw.2.2.1,
    ← image_inter (join hc).injective,prod_inter_prod,
    inter_eq_self_of_subset_right (preimage_mono (hu.shrink h₀)),
    inter_eq_self_of_subset_left (preimage_mono (hw.shrink h₀)),
    join_image hc hu'.2.2.1 hw'.2.2.1,smul_add_sets]

theorem product_maximal (μ : Measure X) [μ.IsAddHaarMeasure] (hc : IsCompl E F)
    (hu : Factor b E U) (hw : Factor b F W) (hr : r ∈ Ioc (0:ℝ) 1) :
    overlap μ (U+r • W) (r • U+W) = μ.real ((U+r • W) ∩ (r • U+W)) := by
  refine le_antisymm ?_ (inter_le_overlap μ (hu.1.add (hw.1.smul r)) _)
  rw [product_inter hc hu hw hr,smul_add_sets]
  exact ciSup_le (translated_overlap μ hc hu hw hr.1)

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem add_dilate (h : Convex ℝ K) (hr : 0 ≤ r) : K + r • K = (1+r) • K := by
  rw [h.add_smul zero_le_one hr,one_smul]

theorem product_sum (hu : Factor b E U) (hw : Factor b F W) (hr : 0 ≤ r) :
    (U+r • W) + (r • U+W) = (1+r) • (U+W) := by
  rw [add_add_add_comm,add_comm (r • W),add_dilate hu.2.1 hr,add_dilate hw.2.1 hr,smul_add_sets]

end Paper
end
