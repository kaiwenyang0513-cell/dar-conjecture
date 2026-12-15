module

public import Paper.CurvatureRadius
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

open ConvexVol.Radial Metric SupportSets CutFamily
open scoped ContDiff
namespace Sections
namespace SmoothBody
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {K L D : Set X} {u v x y : X} {s t r : ℝ}

/-! ## Local inversion of the homogeneous extension of the support map -/

theorem local_chart {F : X → X} (h : ContDiffAt ℝ ∞ F u)
    (hi : Function.Injective (fderiv ℝ F u)) :
    ∃ W : X → X, ContDiffAt ℝ ∞ W (F u) ∧ W (F u) = u ∧ ∀ᶠ y in 𝓝 (F u), F (W y) = y := by
  let l := (fderiv ℝ F u).toLinearMap
  have hb : Function.Bijective l := ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  let f := (LinearEquiv.ofBijective l hb).toContinuousLinearEquiv
  have hd : HasFDerivAt F f.toContinuousLinearMap u := (h.differentiableAt (by simp)).hasFDerivAt
  let E := h.toOpenPartialHomeomorph F hd (by simp)
  have hu : u ∈ E.source := h.mem_toOpenPartialHomeomorph_source hd (by simp)
  refine ⟨E.symm,h.to_localInverse hd (by simp),E.left_inv hu,?_⟩
  filter_upwards [E.open_target.mem_nhds (E.map_source hu)] with y hy
  exact E.right_inv hy

theorem cone_smooth (h : SmoothBody D) (hu : u ≠ 0) :
    ContDiffAt ℝ ∞ (Face.point D) u :=
  (contDiffAt_id.norm ℝ hu).smul (h.smooth_contact hu)

theorem cone_deriv (h : SmoothBody D) (hu : ‖u‖ = 1) (v : X) :
    fderiv ℝ (Face.point D) u v = fderiv ℝ (contact D) u v + ⟪u,v⟫ • contact D u := by
  have hn := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  have hh := (norm_derivative hn).smul ((h.smooth_contact hn).differentiableAt (by simp)).hasFDerivAt
  change fderiv ℝ ((fun y : X => ‖y‖) • contact D) u v = _
  rw [hh.fderiv,hu,one_smul,inv_one,one_smul]
  rfl

theorem cone_injective (h : SmoothBody D) (hd : Window D) (hu : ‖u‖ = 1) :
    Function.Injective (fderiv ℝ (Face.point D) u) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hn := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  rw [h.cone_deriv hu] at hv
  have hh := congrArg (inner ℝ u) hv
  rw [inner_add_right,h.tangent_contact hn,zero_add,real_inner_smul_right,
    (h.contact_mem hn).2,inner_zero_right] at hh
  have he := (mul_eq_zero.mp hh).resolve_right (ht_pos hd hn).ne'
  rw [he,zero_smul,add_zero] at hv
  by_contra hv'
  exact (h.curvature_pos hu he hv').ne' (by rw [hv,inner_zero_right])

variable [Nontrivial X]

theorem gauge_point (h : SmoothBody D) (hd : Window D) (hu : u ≠ 0) :
    rate D (Face.point D u) = ‖u‖ := by
  rw [Face.point_eq h.toSolid ((h.smooth u hu).differentiableAt (by simp)) (h.contact_mem hu),
    rate_hom hd (norm_nonneg _),(Gauge.edge hd).mp (Gauge.boundary hd.toSolid (h.contact_mem hu) hu),
    mul_one]

theorem smooth_gauge (h : SmoothBody D) (hd : Window D) (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (rate D) x := by
  let u := Gauge.normal D x
  let r := rate D x
  have hr : 0 < r := rate_pos hd hx
  have hn : u ≠ 0 := Gauge.normal_ne hd hx
  have hu : ‖u‖ = 1 := Gauge.unit hd hx
  have he : Face.point D u = project D x := by
    rw [Face.point_eq h.toSolid ((h.smooth u hn).differentiableAt (by simp))
      (Gauge.normal_spec hd hx).2,hu,one_smul]
  obtain ⟨W,hw,hw',hi⟩ := local_chart (h.cone_smooth hn) (h.cone_injective hd hu)
  have hh : ContDiffAt ℝ ∞ (rate D) (Face.point D u) := by
    refine (hw.norm ℝ (hw'.trans_ne hn)).congr_of_eventuallyEq ?_
    filter_upwards [hi,hw.continuousAt.eventually (eventually_ne_nhds (hw'.trans_ne hn))]
      with y hy hy'
    exact (congrArg (rate D) hy.symm).trans (h.gauge_point hd hy')
  rw [he] at hh
  let F : X → X := fun y => r⁻¹ • y
  have hF : ContDiff ℝ ∞ F := contDiff_const.smul contDiff_id
  have hh' : ContDiffAt ℝ ∞ (rate D) (F x) := hh
  refine ((contDiffAt_const (c:=r)).mul (hh'.comp x hF.contDiffAt)).congr_of_eventuallyEq ?_
  filter_upwards with y
  change rate D y = r * rate D (r⁻¹ • y)
  rw [rate_hom hd (inv_pos.mpr hr).le,mul_inv_cancel_left₀ hr.ne']

end SmoothBody
end Sections
end Paper
end
