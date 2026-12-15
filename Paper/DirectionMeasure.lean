module

public import Paper.AveragedGauge

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

open ConvexVol.Radial Metric SupportSets CutFamily
open scoped ContDiff
namespace Sections
namespace RegularGauge
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {K L D : Set X} {u v x y : X} {s t r : ℝ}
variable {a b c d M C B η δ : ℝ} {z : X}

open Rotations
variable {I : Type*} [Fintype I] (e : OrthonormalBasis I ℝ X)

variable [MeasurableSpace X] [BorelSpace X]

/-! ## The distribution of unit directions, without a normalization constant -/

def directions (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] : Measure X :=
  (volume.restrict (ballRef X)).map unitize

instance directions_finite : IsFiniteMeasure (directions X) := by
  let : IsFiniteMeasure (volume.restrict (ballRef X)) :=
    isFiniteMeasure_restrict.mpr (ball_window (X:=X)).compact.measure_lt_top.ne
  unfold directions
  infer_instance

omit [FiniteDimensional ℝ X] in
theorem direction_meas : Measurable (unitize (X:=X)) :=
  measurable_id.norm.inv.smul measurable_id

theorem preserves (g : GroupOf X) :
    MeasurePreserving (act g) (directions X) (directions X) := by
  let U : X ≃ₗᵢ[ℝ] X := LinearIsometryEquiv.ofSurjective
    (⟨(act g).toLinearMap,act_norm g⟩ : X →ₗᵢ[ℝ] X)
    (fun x => ⟨act g⁻¹ x,by change act g (act g⁻¹ x) = x; rw [← act_mul,mul_inv_cancel]; rfl⟩)
  have h : MeasurePreserving (act g) (volume.restrict (ballRef X)) (volume.restrict (ballRef X)) := by
    have hh : MeasurePreserving (act g) volume volume := U.measurePreserving
    have hs : (act g) ⁻¹' ballRef X = ballRef X := by
      ext x; simp only [mem_preimage,ballRef,mem_closedBall_zero_iff,act_norm]
    simpa only [hs] using hh.restrict_preimage (s:=ballRef X) measurableSet_closedBall
  refine ⟨(act g).continuous.measurable,?_⟩
  have he : act g ∘ unitize = unitize ∘ act g := by
    ext x
    simp only [Function.comp_apply,unitize,map_smul,act_norm]
  rw [directions,Measure.map_map (act g).continuous.measurable direction_meas,he,
    ← Measure.map_map direction_meas (act g).continuous.measurable,h.map_eq]

variable [Nontrivial X]

theorem unit_ae : ∀ᵐ x ∂directions X, ‖x‖ = 1 := by
  rw [directions,ae_map_iff direction_meas.aemeasurable
    (isClosed_eq continuous_norm continuous_const).measurableSet]
  filter_upwards [ae_restrict_of_ae (show ∀ᵐ x : X ∂volume, x ≠ 0 by simp [ae_iff])] with x hx
  exact norm_smul_inv_norm (𝕜:=ℝ) hx

omit [MeasurableSpace X] [BorelSpace X] in
theorem rate_ball (x : X) : rate (ballRef X) x = ‖x‖ := by
  have h : polarBody (ballRef X) = ballRef X := by
    ext y
    change ht (ballRef X) y ≤ 1 ↔ y ∈ closedBall (0:X) 1
    rw [ball_height,mem_closedBall_zero_iff]
  rw [← height_polar ball_window,h,ball_height]

theorem law_direction {P : X → Prop} (hp : MeasurableSet {x | P x})
    (h : ∀ᵐ x ∂directions X, P x) : ∀ᵐ z ∂Area.law (ballRef X), P z.2 := by
  rw [directions,ae_map_iff direction_meas.aemeasurable hp] at h
  rw [Area.as_map ball_window,ae_map_iff (Area.point_meas ball_window).aemeasurable
    (show MeasurableSet {z : X × X | P z.2} from hp.preimage measurable_snd)]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  change ∀ᵐ x ∂volume.restrict (ballRef X), P (Area.point ball_window x).2
  simpa only [Area.point,project,rate_ball,unitize] using h

end RegularGauge
end Sections
end Paper
end
