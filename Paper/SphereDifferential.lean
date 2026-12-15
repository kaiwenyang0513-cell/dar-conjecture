module

public import Paper.GaugeDiff
public import Paper.GraphHessian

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

/-! ## The derivative of normalization and the tangent projection -/

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

def tangentProj (u : X) : X →L[ℝ] X :=
  ContinuousLinearMap.id ℝ X - (innerSL ℝ u).smulRight u

def unitize (x : X) := ‖x‖⁻¹ • x

theorem tangent_apply (u v : X) : tangentProj u v = v - ⟪u,v⟫ • u := rfl

theorem tangent_orthogonal (hu : ‖u‖ = 1) (v : X) : ⟪u,tangentProj u v⟫ = 0 := by
  rw [tangent_apply,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu,
    one_pow,mul_one,sub_self]

theorem tangent_self (hu : ‖u‖ = 1) : tangentProj u u = 0 := by
  rw [tangent_apply,real_inner_self_eq_norm_sq,hu,one_pow,one_smul,sub_self]

theorem tangent_adjoint (u v w : X) : ⟪tangentProj u v,w⟫ = ⟪v,tangentProj u w⟫ := by
  rw [tangent_apply,tangent_apply,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_comm v u,mul_comm]

theorem tangent_continuous : Continuous (tangentProj (X:=X)) :=
  continuous_const.sub ((((ContinuousLinearMap.smulRightL ℝ X X).continuous).comp
    (innerSL ℝ).continuous).clm_apply continuous_id)

theorem norm_derivative (hx : x ≠ 0) :
    HasFDerivAt (fun y : X => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hh := (hasFDerivAt_id (𝕜:=ℝ) x).norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  simp only [id_eq,Real.sqrt_sq (norm_nonneg _),ContinuousLinearMap.comp_id] at hh
  convert hh using 1
  ext v
  simp only [smul_apply,smul_eq_mul]
  ring

theorem unit_derivative (hx : x ≠ 0) :
    HasFDerivAt unitize (‖x‖⁻¹ • tangentProj (unitize x)) x := by
  have hi := (hasDerivAt_inv (norm_ne_zero_iff.mpr hx)).comp_hasFDerivAt _ (norm_derivative hx)
  convert hi.smul (hasFDerivAt_id x) using 1
  · rfl
  ext v
  simp only [smul_apply,tangent_apply,unitize,real_inner_smul_left,
    add_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,
    ContinuousLinearMap.id_apply,Function.comp_apply,id_eq,smul_eq_mul]
  rw [← inv_pow]
  module

end Sections
end Paper
end
