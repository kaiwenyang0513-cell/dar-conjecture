module

public import Paper.TiltedArea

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

namespace Equality
open Scalar Real
variable {s r t : ℝ} {f g : X → ℝ} {P Q : Set X}

open Area
variable [Nontrivial X] {φ : X → ℝ} {A : Set X}

/-! ## Dilation and the surface measure at the minimizing tilt -/

omit [Nontrivial X] [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
    [InnerProductSpace ℝ X] [NormedAddCommGroup X] in
theorem same_deriv {F : ℝ → ℝ} {a b : ℝ} (ha : HasDerivWithinAt F a (Ici 0) 0)
    (hb : HasDerivWithinAt F b (Ici 0) 0) : a = b :=
  (ha.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans (hb.derivWithin (uniqueDiffWithinAt_Ici 0))

omit [MeasurableSpace X] [BorelSpace X] in
theorem cut_scale (hd : Window D) (hr : 0 < r) (hc : Continuous φ) (t : ℝ) :
    ((Test.direction (fun u => r*φ u) (continuous_const.mul hc)).cut (hd.smul hr)).perturb t =
      r • ((Test.direction φ hc).cut hd).perturb t := by
  ext x
  rw [Test.cut_iff,mem_smul_set_iff_inv_smul_mem₀ hr.ne',Test.cut_iff]
  apply forall_congr'
  intro u
  apply forall_congr'
  intro _
  rw [Face.height_scale hd.toSolid hr.le,real_inner_smul_right]
  change ⟪u,x⟫ + t*(r*φ u) ≤ r*ht D u ↔ r⁻¹*⟪u,x⟫ + t*φ u ≤ ht D u
  conv_rhs => rw [← mul_le_mul_iff_right₀ hr,mul_add,mul_inv_cancel_left₀ hr.ne',mul_left_comm r t]

theorem law_scale (hd : Window D) (hr : 0 < r) (hc : Continuous φ) :
    r*(∫ u, φ u ∂normalLaw (r • D)) = ∫ u, φ u ∂normalLaw D := by
  have h₁ := normal_deriv (hd.smul hr)
    (show Continuous (fun u => r*φ u) from continuous_const.mul hc)
  have h₂ := (normal_deriv hd hc).const_add (log (r^d))
  rw [integral_const_mul] at h₁
  apply neg_injective
  apply same_deriv h₁
  apply h₂.congr_of_eventuallyEq_of_mem _ (show (0:ℝ) ∈ Ici 0 from le_rfl)
  have hw : ∀ᶠ t in 𝓝[≥] (0:ℝ), Window (((Test.direction φ hc).cut hd).perturb t) := by
    rw [show Ici (0:ℝ) = Ioi 0 ∪ {0} by ext; simp [le_iff_eq_or_lt,eq_comm],nhdsWithin_union,
      nhdsWithin_singleton,eventually_sup]
    exact ⟨(Test.direction φ hc).eventual_window hd,by
      rw [eventually_pure,perturb_zero,Test.body];exact hd⟩
  filter_upwards [hw] with t ht
  rw [cut_scale hd hr hc,Tilt.scale volume _ hr,log_mul (by positivity) (psi_pos volume ht).ne']

omit [MeasurableSpace X] [BorelSpace X] in
theorem cut_by_height (hd : Window D) (ht' : 0 < 1-t) :
    ((Test.direction (ht D) hd.continuous).cut hd).perturb t = (1-t) • D := by
  ext x
  let F := Test.direction (ht D) hd.continuous
  rw [F.cut_iff,← F.body (hd.smul ht')]
  constructor
  · intro hx u
    change ⟪u.val,x⟫ ≤ ht ((1-t) • D) u.val
    rw [Face.height_scale hd.toSolid ht'.le]
    have h : ⟪u.val,x⟫ + t*ht D u.val ≤ ht D u.val :=
      hx u.val (mem_sphere_zero_iff_norm.mp u.property)
    linarith
  intro hx u hu
  have h : ⟪u,x⟫ ≤ ht ((1-t) • D) u := hx ⟨u,mem_sphere_zero_iff_norm.mpr hu⟩
  rw [Face.height_scale hd.toSolid ht'.le] at h
  change ⟪u,x⟫ + t*ht D u ≤ ht D u
  linarith

end Equality

end Paper
end
