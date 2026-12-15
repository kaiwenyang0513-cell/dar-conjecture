module

public import Paper.Relabel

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

open ConvexVol.Radial Metric SupportSets CutFamily

namespace Area
variable [Nontrivial X]

/-! ## Joint area measure of the normal and the position -/

def weight (hd : Window D) (y : X) := ENNReal.ofReal (jacobian (unitNormals volume hd) y)
def point (hd : Window D) (y : X) := ((unitNormals volume hd).dir y,project D y)

open scoped Classical in
def law (D : Set X) : Measure (X × X) :=
  if h : Window D then ((volume.restrict D).withDensity (weight h)).map (point h) else 0

theorem weight_meas (hd : Window D) : Measurable (weight hd) :=
  (jac_meas (unitNormals volume hd)).ennreal_ofReal

theorem point_meas (hd : Window D) : Measurable (point hd) :=
  (unitNormals volume hd).meas.prodMk (measurable_project hd)

theorem as_map (hd : Window D) :
    law D = ((volume.restrict D).withDensity (weight hd)).map (point hd) := by
  rw [law,dite_eq_left hd]

instance law_finite : IsFiniteMeasure (law D) := by
  by_cases hd : Window D
  · rw [as_map hd]
    let h := unitNormals volume hd
    obtain ⟨M,hM⟩ := jac_bound h
    let := isFiniteMeasure_restrict.mpr (hd.compact.measure_lt_top (μ:=volume)).ne
    have hi : Integrable (jacobian h) (volume.restrict D) :=
      Integrable.of_bound (jac_meas h).aestronglyMeasurable M (Eventually.of_forall hM)
    let : IsFiniteMeasure ((volume.restrict D).withDensity (weight hd)) :=
      isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
    infer_instance
  rw [law,dite_eq_right hd]
  infer_instance

theorem integral (hd : Window D) {f : X → X → ℝ} (hm : Measurable (Function.uncurry f)) :
    ∫ p, Function.uncurry f p ∂law D = surface volume D f := by
  rw [as_map hd,surface_eq (unitNormals volume hd),
    integral_map (point_meas hd).aemeasurable hm.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (weight_meas hd)
      (Eventually.of_forall (fun y => ENNReal.ofReal_lt_top))]
  simp only [Function.uncurry,weight,point,ENNReal.toReal_ofReal (jac_nonneg _ _),smul_eq_mul]
  rfl

theorem supported (hd : Window D) : ∀ᵐ p ∂law D, ‖p.1‖ = 1 ∧ p.2 ∈ face D p.1 := by
  have hm : MeasurableSet {p : X × X | ‖p.1‖ = 1 ∧ p.2 ∈ face D p.1} := by
    have hc : IsClosed {p : X × X | ‖p.1‖ = 1} := isClosed_eq continuous_fst.norm continuous_const
    exact (hc.inter (Face.closed_graph hd.toSolid)).measurableSet
  rw [as_map hd,ae_map_iff (point_meas hd).aemeasurable hm]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  let N := unitNormals volume hd
  filter_upwards [ae_restrict_of_ae N.normal] with y hy
  exact ⟨dir_unit N y,project_mem hd y,(hy _ (N.unit y)).mpr rfl⟩

theorem carrier (hd : Window D) : ∀ᵐ p ∂law D, p ∈ sphere (0:X) 1 ×ˢ D := by
  filter_upwards [supported hd] with p hp
  exact ⟨mem_sphere_zero_iff_norm.mpr hp.1,hp.2.1⟩

theorem continuous_integrable (hd : Window D) {f : X × X → ℝ} (hf : Continuous f) :
    Integrable f (law D) := by
  obtain ⟨M,hM⟩ := ((isCompact_sphere (0:X) 1).prod hd.compact).exists_bound_of_continuousOn
    hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable M ((carrier hd).mono fun p hp => hM p hp)

end Area

end Paper
end
