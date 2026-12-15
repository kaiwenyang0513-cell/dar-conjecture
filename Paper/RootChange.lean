module

public import Paper.AreaOrder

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

namespace Area
open Scalar
variable {m : ℕ} {a b c t s : ℝ}

variable {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {P Q R U V W : Measure E} {T : E → F}

/-! ## Changing the common reference and slope coordinates -/

theorem plane_weight (m : ℕ) (t : ℝ) (P Q : Measure E) (f : E → ℝ≥0∞) :
    (plane m t P Q).withDensity f = plane m t (P.withDensity f) (Q.withDensity f) := by
  rw [plane,withDensity_add_measure,withDensity_smul_measure,withDensity_smul_measure,plane]

theorem weight_mono (h : R ≤ W) (f : E → ℝ≥0∞) : R.withDensity f ≤ W.withDensity f := by
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [withDensity_apply _ hA,withDensity_apply _ hA]
  exact lintegral_mono' (Measure.restrict_mono (Subset.refl _) h) le_rfl

theorem SubMass.weight (h : SubMass m P Q R) (f : E → ℝ≥0∞) :
    SubMass m (P.withDensity f) (Q.withDensity f) (R.withDensity f) := by
  intro t ht
  rw [← plane_weight]
  exact weight_mono (h t ht) _

theorem RootOrder.weight [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : RootOrder m P Q W) {f : E → ℝ≥0∞} (hf : Measurable f) (ht : ∀ x, f x ≠ ∞) :
    RootOrder m (P.withDensity f) (Q.withDensity f) (W.withDensity f) := by
  intro R _ hr
  have hu (ν : Measure E) : (ν.withDensity f).withDensity f⁻¹ ≤ ν := by
    rw [← withDensity_mul _ hf hf.inv]
    exact (withDensity_mono (μ:=ν) (g:=1)
      (Eventually.of_forall fun x => ENNReal.mul_inv_le_one (f x))).trans_eq withDensity_one
  have hh := (hr.weight f⁻¹).enlarge (hu P) (hu Q)
  have hd : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by norm_num
  have : IsFiniteMeasure (R.withDensity f⁻¹) :=
    isFiniteMeasure_of_le _ (hh _ hd)
  have hz : ∀ᵐ x ∂R, f x ≠ 0 := by
    apply Eventually.filter_mono (ae_mono (hr _ hd))
    rw [← plane_weight,ae_withDensity_iff hf]
    exact Eventually.of_forall fun _ hx => hx
  have he := weight_mono (h _ hh) f
  rw [← withDensity_mul _ hf.inv hf,withDensity_congr_ae (g:=1) (by
    filter_upwards [hz] with x hx
    exact ENNReal.inv_mul_cancel hx (ht x)),withDensity_one] at he
  exact he

theorem RootOrder.map [MeasurableEq F] (h : RootOrder m P Q W) {S : F → E}
    (ht : Measurable T) (hs : Measurable S)
    (hp : S ∘ T =ᵐ[P] id) (hq : S ∘ T =ᵐ[Q] id) :
    RootOrder m (P.map T) (Q.map T) (W.map T) := by
  intro R _ hr
  have hh := hr.map hs
  rw [Measure.map_map hs ht,Measure.map_map hs ht,Measure.map_congr hp,Measure.map_congr hq,
    Measure.map_id,Measure.map_id] at hh
  have hu {ν : Measure E} (hn : S ∘ T =ᵐ[ν] id) : T ∘ S =ᵐ[ν.map T] id := by
    rw [EventuallyEq,ae_map_iff ht.aemeasurable (measurableSet_eq_fun (ht.comp hs) measurable_id)]
    filter_upwards [hn] with x hx
    exact congrArg T hx
  have hi : T ∘ S =ᵐ[R] id := by
    apply Eventually.filter_mono (ae_mono (hr (1/2) (by norm_num)))
    exact ae_add_measure_iff.mpr
      ⟨Measure.ae_smul_measure (hu hp) _,Measure.ae_smul_measure (hu hq) _⟩
  have he := Measure.map_mono (h _ hh) ht
  rwa [Measure.map_map ht hs,Measure.map_congr hi,Measure.map_id] at he

end Area

end Paper
end
