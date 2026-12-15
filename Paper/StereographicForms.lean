module

public import Paper.CycleTransport
public import Paper.HighDegree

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

namespace DeRham
open scoped ContDiff
open Submodule
namespace SphereChart
variable {e x : X} {S W : Set X} {p : ℕ}
omit [MeasurableSpace X] [BorelSpace X]

/-! ## A spherical chart avoiding one pole on a compact carrier -/

abbrev Plane (e : X) := (ℝ ∙ e)ᗮ

def back (e : X) (u : Plane e) := e + (2 / ‖(u:X) - e‖^2) • ((u:X) - e)

def forward (e x : X) := (‖x‖ - ⟪e,x⟫)⁻¹ • (Plane e).orthogonalProjectionOnto x

omit [FiniteDimensional ℝ X] in
theorem back_smooth (he : ‖e‖ = 1) : ContDiff ℝ ∞ (back e) := by
  have hh : ContDiff ℝ ∞ (fun u : Plane e => (u:X) - e) :=
    (Plane e).subtypeL.contDiff.sub contDiff_const
  have hn (u : Plane e) : ‖(u:X)-e‖^2 ≠ 0 := by
    have hp : ⟪e,(u:X)⟫ = 0 := mem_orthogonal_singleton_iff_inner_right.mp u.property
    intro h
    have ht := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h))
    rw [ht,real_inner_self_eq_norm_sq,he] at hp
    norm_num at hp
  exact contDiff_const.add ((contDiff_const.div (hh.norm_sq ℝ) hn).smul hh)

omit [FiniteDimensional ℝ X] in
theorem vector (he : ‖e‖ = 1) (hx : ⟪e,x⟫ < ‖x‖) :
    (forward e x : X) - e = (‖x‖ - ⟪e,x⟫)⁻¹ • (x - ‖x‖ • e) := by
  have ht := (sub_pos.mpr hx).ne'
  rw [forward,Submodule.coe_smul_of_tower,coe_orthogonalProjectionOnto_apply,
    starProjection_orthogonal,sub_apply,ContinuousLinearMap.id_apply,
    starProjection_unit_singleton ℝ he]
  calc
    _ = (‖x‖ - ⟪e,x⟫)⁻¹ • (x - ⟪e,x⟫ • e - (‖x‖ - ⟪e,x⟫) • e) := by
      conv_rhs => rw [smul_sub,inv_smul_smul₀ ht]
    _ = _ := by rw [sub_smul,sub_sub_eq_add_sub,sub_add_cancel]

omit [FiniteDimensional ℝ X] in
theorem inverse (he : ‖e‖ = 1) (hx : ⟪e,x⟫ < ‖x‖) :
    back e (forward e x) = ‖x‖⁻¹ • x := by
  have hn : ‖x‖ ≠ 0 := by
    intro h
    rw [norm_eq_zero.mp h,inner_zero_right,norm_zero] at hx
    exact (lt_irrefl _ hx)
  have ht := (sub_pos.mpr hx).ne'
  have hv : ‖x - ‖x‖ • e‖^2 = 2 * ‖x‖ * (‖x‖-⟪e,x⟫) := by
    rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_norm,he,real_inner_smul_right,real_inner_comm e]
    ring
  rw [back,vector he hx,norm_smul,mul_pow,hv,Real.norm_eq_abs, sq_abs,smul_smul,
    show 2 / ((‖x‖ - ⟪e,x⟫)⁻¹ ^ 2 * (2 * ‖x‖ * (‖x‖ - ⟪e,x⟫))) *
      (‖x‖ - ⟪e,x⟫)⁻¹ = ‖x‖⁻¹ by field_simp,smul_sub,inv_smul_smul₀ hn]
  abel

end SphereChart

end DeRham
end Paper
end
