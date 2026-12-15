module

public import Paper.Transfer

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

namespace Energy

/-! ## Correlation as the density of the difference of two points -/

def mark (D : Set X) := D.indicator (fun _ => (1:ℝ))
def cross (K L : Set X) (z : X) := volume.real (K ∩ (z +ᵥ L))

theorem neg_volume (D : Set X) : volume.real (-D) = volume.real D := by
  rw [← image_neg_eq_neg]
  exact volume_isometry (LinearIsometryEquiv.neg ℝ) D

theorem neg_solid (hd : Solid D) : Solid (-D) :=
  solid_of_pos hd.compact.neg hd.convex.neg ((neg_volume D).symm ▸ hd.pos volume :
    0 < volume.real (-D))

theorem cross_neg (D : Set X) (z : X) : cross (-D) (-D) z = cross D D z := by
  have he : -D ∩ (z +ᵥ (-D)) = -(D ∩ ((-z) +ᵥ D)) := by
    ext x
    simp only [Set.mem_neg,mem_inter_iff,mem_vadd_set_iff_neg_vadd_mem,vadd_eq_add,neg_add,
      neg_neg]
  rw [cross,cross,he,neg_volume,← vol_translate volume (D ∩ ((-z) +ᵥ D)) z,
    vadd_set_inter,vadd_vadd,add_neg_cancel,zero_vadd,inter_comm]

theorem cross_vanish {z : X} (hz : z ∉ K-L) : cross K L z = 0 := by
  have he : K ∩ (z +ᵥ L) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨hx,y,hy,rfl⟩
    exact hz (mem_sub.mpr ⟨_,hx,y,hy,add_sub_cancel_right _ _⟩)
  rw [cross,he,measureReal_empty]

theorem cross_cont (hk : Solid K) (hl : Solid L) :
    Continuous (cross K L) := continuous_inter volume hk.compact hl

theorem cross_integrable (hk : Solid K) (hl : Solid L) {F : X → ℝ} (hf : Continuous F) :
    Integrable (fun z => cross K L z * F z) volume := by
  have hc : IsCompact (K-L) := by
    change IsCompact (image2 (· - ·) K L)
    rw [← image_prod]
    exact (hk.compact.prod hl.compact).image (continuous_fst.sub continuous_snd)
  refine (((cross_cont hk hl).mul hf).continuousOn.integrableOn_compact hc).integrable_of_forall_notMem_eq_zero ?_
  intro z hz
  rw [Pi.mul_apply,cross_vanish hz,zero_mul]

theorem as_integral (K : Set X) (hl : IsCompact L) (z : X) :
    cross K L z = ∫ x in K, mark L (x-z) := by
  have hu : (fun x => mark L (x-z)) = mark (z +ᵥ L) := by
    ext x
    have he : x ∈ z +ᵥ L ↔ x-z ∈ L := by
      rw [mem_vadd_set_iff_neg_vadd_mem,vadd_eq_add,add_comm,sub_eq_add_neg]
    by_cases h : x-z ∈ L
    · rw [mark,mark,indicator_of_mem h,indicator_of_mem (he.mpr h)]
    rw [mark,mark,indicator_of_notMem h,indicator_of_notMem (mt he.mp h)]
  rw [hu,mark,setIntegral_indicator (hl.vadd z).measurableSet,setIntegral_const,smul_eq_mul,mul_one]
  rfl

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem mark_identity (L : Set X) (F : X → ℝ) (x z : X) :
    mark L (x-z) * F z = L.indicator (fun y => F (x-y)) (x-z) := by
  by_cases h : x-z ∈ L
  · rw [mark,indicator_of_mem h,indicator_of_mem h,one_mul,sub_sub_cancel]
  rw [mark,indicator_of_notMem h,indicator_of_notMem h,zero_mul]

theorem difference_test (hk : Solid K) (hl : Solid L) {F : X → ℝ} (hf : Continuous F) :
    (∫ z, cross K L z * F z) = ∫ x in K, ∫ y in L, F (x-y) := by
  let G (z x : X) := mark L (x-z) * F z
  let := isFiniteMeasure_restrict.mpr (hk.compact.measure_lt_top (μ:=volume)).ne
  have hm : Measurable (Function.uncurry G) :=
    ((measurable_const.indicator hl.compact.measurableSet).comp
      (measurable_snd.sub measurable_fst)).mul (hf.measurable.comp measurable_fst)
  have hb : ∀ z, Integrable (fun x => G z x) (volume.restrict K) := by
    intro z
    refine Integrable.of_bound (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      ‖F z‖ (Eventually.of_forall fun x => ?_)
    unfold G mark
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) ((norm_indicator_le_norm_self _ _).trans_eq norm_one)
  have hi : Integrable (Function.uncurry G) (volume.prod (volume.restrict K)) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨Eventually.of_forall hb,?_⟩
    have he (z : X) : (∫ x in K, ‖G z x‖) = cross K L z * ‖F z‖ := by
      unfold G
      have hab (u : X) : ‖mark L u‖ = mark L u := Real.norm_of_nonneg
        (indicator_nonneg (fun _ _ => zero_le_one) _)
      simp_rw [norm_mul,hab]
      rw [integral_mul_const,as_integral K hl.compact]
    simp only [Function.uncurry_apply_pair,he]
    exact cross_integrable hk hl hf.norm
  have hs := integral_integral_swap (f:=G) hi
  have hi₁ (z : X) : (∫ x in K, G z x) = cross K L z * F z := by
    rw [as_integral K hl.compact,← integral_mul_const]
  have hi₂ (x : X) : (∫ z, G z x) = ∫ y in L, F (x-y) := by
    simp_rw [G,mark_identity]
    rw [integral_sub_left_eq_self _ volume x,integral_indicator hl.compact.measurableSet]
  simpa only [hi₁,hi₂] using hs

theorem mass (hk : Solid K) (hl : Solid L) :
    (∫ z, cross K L z) = volume.real K * volume.real L := by
  simpa only [mul_one,setIntegral_const,smul_eq_mul] using
    difference_test hk hl (continuous_const (y:=(1:ℝ)))

end Energy

end Paper
end
