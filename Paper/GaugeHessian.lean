module

public import Paper.DirectionMeasure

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

/-! ## Almost everywhere second differentiability on the sphere -/

variable [Nontrivial X]

abbrev hess (f : X → ℝ) := fderiv ℝ (fderiv ℝ f)

theorem derivative_ratio (hd : Window D) (hp : Padded D a) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : X, x ≠ 0 → y ≠ 0 →
    ‖fderiv ℝ (rate D) y - fderiv ℝ (rate D) x‖ ≤ (C/‖x‖)*‖y-x‖ := by
  obtain ⟨C,hC,h⟩ := control hd hp
  refine ⟨C,hC,fun x y hx hy => ?_⟩
  rw [(Gauge.derivative hd hp hx).fderiv,(Gauge.derivative hd hp hy).fderiv,
    ← map_sub,div_mul_eq_mul_div,le_div_iff₀ (norm_pos_iff.mpr hx)]
  change ‖InnerProductSpace.toDual ℝ X (Gauge.gradient D y - Gauge.gradient D x)‖ * ‖x‖ ≤ _
  rw [LinearIsometryEquiv.norm_map,norm_sub_rev (Gauge.gradient D y),norm_sub_rev y]
  exact h x y hx hy

theorem hess_bound (hd : Window D) (hp : Padded D a) :
    ∃ C : ℝ, ∀ x : X, ‖x‖ = 1 → ‖hess (rate D) x‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := derivative_ratio hd hp
  refine ⟨C,fun x hx => ?_⟩
  have hn := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  by_cases he : DifferentiableAt ℝ (fderiv ℝ (rate D)) x
  · apply he.hasFDerivAt.le_of_lip' hC.le
    filter_upwards [eventually_ne_nhds hn] with y hy
    simpa only [hx,div_one] using h _ _ hn hy
  rw [hess,fderiv_zero_of_not_differentiableAt he]
  exact (norm_zero (E:=X →L[ℝ] X →L[ℝ] ℝ)).trans_le hC.le

theorem derivative_ray (hd : Window D) (hp : Padded D a) (hx : x ≠ 0) (hr : 0 < r) :
    fderiv ℝ (rate D) (r • x) = fderiv ℝ (rate D) x := by
  rw [(Gauge.derivative hd hp (smul_ne_zero hr.ne' hx)).fderiv,
    (Gauge.derivative hd hp hx).fderiv,Gauge.gradient,Gauge.gradient,
    NormalChart.normal_same_ray hd hp hx hr]

variable [MeasurableSpace X] [BorelSpace X]

theorem twice_ae (hd : Window D) (hp : Padded D a) :
    ∀ᵐ x ∂directions X, DifferentiableAt ℝ (fderiv ℝ (rate D)) x := by
  obtain ⟨C,hC,h⟩ := derivative_ratio hd hp
  let U (n : ℕ) := {x : X | ‖x‖⁻¹ < (n:ℝ) ∧ x ≠ 0}
  have ho (n : ℕ) : IsOpen (U n) := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact inter_mem ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hx.2)).eventually
      (gt_mem_nhds hx.1)) (eventually_ne_nhds hx.2)
  have hl (n : ℕ) : LipschitzOnWith (Real.toNNReal (C*n)) (fderiv ℝ (rate D)) (U n) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_eq_norm,dist_eq_norm,Real.coe_toNNReal _ (by positivity)]
    refine (h _ _ hy.2 hx.2).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hy.1.le hC.le
  rw [directions,ae_map_iff direction_meas.aemeasurable (measurableSet_of_differentiableAt ℝ _)]
  apply ae_restrict_of_ae
  filter_upwards [ae_all_iff.mpr (fun n => (hl n).ae_differentiableWithinAt_of_mem (μ:=volume)),
    (show ∀ᵐ x : X ∂volume, x ≠ 0 by simp [ae_iff])] with x hx hn
  obtain ⟨n,hN⟩ := exists_nat_gt ‖x‖⁻¹
  have ht := (hx n ⟨hN,hn⟩).differentiableAt ((ho _).mem_nhds ⟨hN,hn⟩)
  let A : X →L[ℝ] X := ‖x‖ • ContinuousLinearMap.id ℝ X
  have he : A (unitize x) = x := smul_inv_smul₀ (norm_ne_zero_iff.mpr hn) x
  rw [← he] at ht
  refine (ht.comp (unitize x) A.differentiableAt).congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds (show unitize x ≠ 0 from
    smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hn)) hn)] with y hy
  exact (derivative_ray hd hp hy (norm_pos_iff.mpr hn)).symm

end RegularGauge
end Sections
end Paper
end
