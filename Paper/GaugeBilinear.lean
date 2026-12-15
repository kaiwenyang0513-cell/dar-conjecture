module

public import Paper.SmoothedHessian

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

variable [Nontrivial X]

/-! ## The Euclidean Hessian of the gauge on the tangent plane -/

theorem radial_kernel (hd : Window D) (hp : Padded D a) (hx : x ≠ 0)
    (hh : DifferentiableAt ℝ (fderiv ℝ (rate D)) x) (v : X) :
    hess (rate D) x v x = 0 := by
  have h := hh.hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜:=ℝ) x)
  have he : rate D =ᶠ[𝓝 x] fun y => fderiv ℝ (rate D) y (id y) := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    rw [(Gauge.derivative hd hp hy).fderiv]
    exact (Gauge.pairing hd hy).symm
  have eq := congrArg (fun L : X →L[ℝ] ℝ => L v) (h.congr_of_eventuallyEq he).fderiv
  change fderiv ℝ (rate D) x v = fderiv ℝ (rate D) x v + hess (rate D) x v x at eq
  exact (add_left_cancel (eq.symm.trans (add_zero _).symm))

theorem gradient_deriv (hd : Window D) (hp : Padded D a) (hx : x ≠ 0)
    (hh : DifferentiableAt ℝ (fderiv ℝ (rate D)) x) :
    HasFDerivAt (Gauge.gradient D)
      ((InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (hess (rate D) x)) x := by
  let A := (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap
  refine (A.hasFDerivAt.comp x hh.hasFDerivAt).congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hx] with y hy
  rw [Function.comp_apply,(Gauge.derivative hd hp hy).fderiv]
  exact ((InnerProductSpace.toDual ℝ X).symm_apply_apply _).symm

theorem normal_pair (hd : Window D) (hp : Padded D a) (hx : x ≠ 0)
    (hh : DifferentiableAt ℝ (fderiv ℝ (rate D)) x) (v w : X)
    (hw : ⟪Gauge.normal D x,w⟫ = 0) :
    ⟪w,fderiv ℝ (Gauge.normal D) x v⟫ =
      ht D (Gauge.normal D x) * hess (rate D) x v w := by
  have hg := gradient_deriv hd hp hx hh
  have ht := (unit_derivative (NormalChart.gradient_ne hd hx)).comp x hg
  have he : Gauge.normal D =ᶠ[𝓝 x] unitize ∘ Gauge.gradient D :=
    (eventually_ne_nhds hx).mono fun y hy => (NormalChart.gradient_normal hd hy).symm
  rw [(ht.congr_of_eventuallyEq he).fderiv,ContinuousLinearMap.comp_apply,
    smul_apply,real_inner_smul_right,NormalChart.gradient_norm hd hx,
    inv_inv,NormalChart.gradient_normal hd hx,← tangent_adjoint,tangent_apply,hw,zero_smul,sub_zero,
    real_inner_comm]
  congr 1
  exact congrArg (fun L : X →L[ℝ] ℝ => L w)
    ((InnerProductSpace.toDual ℝ X).apply_symm_apply (hess (rate D) x v))

omit [Nontrivial X] [FiniteDimensional ℝ X] in
theorem norm_hess (hx : ‖x‖ = 1) (v w : X) (hv : ⟪x,v⟫ = 0) :
    hess (fun z : X => ‖z‖) x v w = ⟪v,w⟫ := by
  have hn := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  have ht := (innerSL ℝ).hasFDerivAt.comp x (unit_derivative hn)
  have he : fderiv ℝ (fun z : X => ‖z‖) =ᶠ[𝓝 x] innerSL ℝ ∘ unitize := by
    filter_upwards [eventually_ne_nhds hn] with z hz
    rw [(norm_derivative hz).fderiv,Function.comp_apply,unitize,map_smul]
  rw [hess,(ht.congr_of_eventuallyEq he).fderiv,ContinuousLinearMap.comp_apply,
    smul_apply,unitize,hx,inv_one,one_smul,one_smul,tangent_apply,hv,
    zero_smul,sub_zero,innerSL_apply_apply]

end RegularGauge
end Sections
end Paper
end
