module

public import Paper.PartialChange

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

namespace Sections
open ConvexVol.Radial Metric SupportSets CutFamily
variable {P Q R : Set X} {s γ ε η a b α β r : ℝ} {N : ℕ} [NeZero N] {U : Rotation X N}
    {u x y z : X}

open WithLp Module
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {b₀ c₀ z₀ : Y} {v : X} {t : ℝ}

namespace Tilted
variable {V Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    {q w : Z} {τ σ : V} {O : Set Y}

namespace Planes
variable (C : Planes Y V Z) (H : Upper X Y)
omit [MeasurableSpace X] [BorelSpace X]

/-! ## Integrating the Jacobian by horizontal fibers -/

def joint (D : Set X) :=
  ((volume.restrict (H.base D)).withDensity (C.jac H D)).map (H.globalGrad D)

def row (D : Set X) (t : V) :=
  ((down Z).measure (C.body H D t)).map (C.join t)

omit [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Z] [BorelSpace Z]
    [FiniteDimensional ℝ Z] [FiniteDimensional ℝ V] in
theorem jac_meas (D : Set X) : Measurable (C.jac H D) := by
  have hc : Continuous (fun R : Y →L[ℝ] Y => C.block R) := by
    unfold block
    fun_prop
  exact ((ContinuousLinearMap.continuous_det.comp hc).abs.measurable.comp
    (measurable_fderiv ℝ (H.grad D))).ennreal_ofReal

theorem by_columns (hd : Rounded D) {f : Y → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ w, f w ∂C.joint H D) =
      ∫⁻ q, ∫⁻ v in C.domain H D q,
        C.jac H D (C.join v q) * f (H.globalGrad D (C.join v q)) := by
  let g := (H.base D).indicator (fun b => C.jac H D b * f (H.globalGrad D b))
  have hb : MeasurableSet (H.base D) := isOpen_interior.measurableSet
  have hg : Measurable g := ((C.jac_meas H D).mul (hf.comp (H.global_measurable hd))).indicator hb
  rw [joint,lintegral_map hf (H.global_measurable hd),
    lintegral_withDensity_eq_lintegral_mul _ (C.jac_meas H D) (show Measurable fun b => f (H.globalGrad D b) from hf.comp (H.global_measurable hd))]
  change (∫⁻ b in H.base D, C.jac H D b * f (H.globalGrad D b)) = _
  rw [← lintegral_indicator hb,← C.preserving.lintegral_comp_emb C.coords.measurableEmbedding g,
    Measure.volume_eq_prod,lintegral_prod_symm (fun a => g (C.coords a)) (hg.comp C.coords.measurable).aemeasurable]
  apply lintegral_congr
  intro q
  rw [← lintegral_indicator (C.domain_open H D q).measurableSet]
  apply lintegral_congr
  intro v
  change g (C.join v q) = _
  by_cases hv : C.join v q ∈ H.base D
  · unfold g
    rw [indicator_of_mem hv,indicator_of_mem
      (show v ∈ C.domain H D q from hv)]
  unfold g
  rw [indicator_of_notMem hv,indicator_of_notMem (show v ∉ C.domain H D q from hv)]

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [FiniteDimensional ℝ Y] in
theorem by_rows (hd : Rounded D) {f : Y → ℝ≥0∞} (hf : Measurable f) (t : V) :
    (∫⁻ w, f w ∂C.row H D t) = ∫⁻ q in C.room H D, f (C.join t (C.visible H D t q)) := by
  have hh := C.rounded H hd t
  rw [row,lintegral_map hf (C.join_right t).measurable,Upper.measure,
    lintegral_map' (show Measurable fun y => f (C.join t y) from hf.comp (C.join_right t).measurable).aemeasurable
      (((down Z).grad_continuous hh).aemeasurable isOpen_interior.measurableSet),C.base H]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet (C.room H D) from isOpen_interior.measurableSet)]
    with q hq
  rw [C.visible_eq H hq]
  rfl

end Planes

end Tilted

end Sections
end Paper
end
