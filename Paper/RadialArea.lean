module

public import Paper.ConeVolume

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

open WithLp
variable {R : NormalChart X Y I} {a b c : ℝ} {p : ℕ} {A U : Set X} {y : Y}

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

variable [Nontrivial Y] (R : NormalChart X Y I)

/-! ## The joint law of the outer normal and the boundary point in a radial chart -/

variable [Nonempty I]

theorem law_chart (hd : Window D) (hp : Padded D a) {f : Y × Y → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ z, f z ∂Area.law D) =
      ∫⁻ x, ENNReal.ofReal (R.area D x) * f (R.normal D x,R.ray D x) := by
  let g (x : X) := ENNReal.ofReal (R.area D x) * f (R.normal D x,R.ray D x)
  have hg : Measurable g := (R.area_continuous hd hp).measurable.ennreal_ofReal.mul
    (hf.comp (((R.normal_continuous hd hp).prodMk (R.ray_continuous hd)).measurable))
  have hm : Measurable (radialWeight (Fintype.card I)) :=
    (measurable_const.mul (measurable_id'.pow_const _)).ennreal_ofReal
  rw [law_gauge hd hp hf,R.cone_substitute hd hp]
  have he : (∫⁻ z in Ioc (0:ℝ) 1 ×ˢ (univ : Set X),
      radialWeight (Fintype.card I) z.1 * g z.2) = ∫⁻ x, g x := by
    rw [Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ,
      lintegral_prod_mul hm.aemeasurable hg.aemeasurable,weight_integral,one_mul]
  refine Eq.trans ?_ he
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with z hz
  rw [← mul_assoc,R.weight_split hd hp hz.1.1,R.cone_normal hd hp hz.1.1,
    (R.cone_inverse hd hz.1.1).2.2,mul_assoc]

theorem law_map (hd : Window D) (hp : Padded D a) :
    Area.law D = (volume.withDensity (fun x => ENNReal.ofReal (R.area D x))).map
      (fun x => (R.normal D x,R.ray D x)) := by
  have hm := ((R.normal_continuous hd hp).prodMk (R.ray_continuous hd)).measurable
  ext S hS
  have he := R.law_chart hd hp (f:=S.indicator 1) (measurable_const.indicator hS)
  rw [lintegral_indicator_one hS] at he
  rw [Measure.map_apply hm hS,withDensity_apply _ (hS.preimage hm),← lintegral_indicator (hS.preimage hm)]
  refine he.trans (lintegral_congr fun x => ?_)
  by_cases h : (R.normal D x,R.ray D x) ∈ S
  · rw [indicator_of_mem h,indicator_of_mem (show x ∈ (fun x => (R.normal D x,R.ray D x)) ⁻¹' S from h),Pi.one_apply,mul_one]
  rw [indicator_of_notMem h,indicator_of_notMem (show x ∉ (fun x => (R.normal D x,R.ray D x)) ⁻¹' S from h),mul_zero]

theorem law_null (hd : Window D) (hp : Padded D a)
    {P : Y × Y → Prop} (hm : MeasurableSet {z | P z}) :
    (∀ᵐ z ∂Area.law D, P z) ↔ ∀ᵐ x ∂volume, P (R.normal D x,R.ray D x) := by
  have he := (R.area_continuous hd hp).measurable.ennreal_ofReal
  rw [R.law_map hd hp,ae_map_iff (((R.normal_continuous hd hp).prodMk
    (R.ray_continuous hd)).measurable.aemeasurable) hm,ae_withDensity_iff he]
  exact ⟨fun h => h.mono fun x hx => hx (ENNReal.ofReal_pos.mpr (R.area_pos hd x)).ne',
    fun h => h.mono fun _ hx _ => hx⟩

end NormalChart
end Paper
end
