module

public import Paper.SphereDifferential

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

namespace Upper
variable (H : Upper X Y)
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

/-! ## The slope chart on the unit sphere -/

def sphereMap (w : Y) := unitize (H.direction w)

def slopeDiff (u : X) : Y →L[ℝ] X :=
  ⟪u,H.e⟫ • ((tangentProj u).comp H.F.emb.toContinuousLinearMap)

theorem sphere_inverse (hu : ‖u‖ = 1) (ht : 0 < ⟪u,H.e⟫) :
    H.sphereMap (H.slope u) = u := by
  rw [sphereMap,unitize,H.direction_slope ht,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr ht),hu,mul_one,inv_inv,smul_inv_smul₀ ht.ne']

theorem sphere_derivative (hu : ‖u‖ = 1) (ht : 0 < ⟪u,H.e⟫) :
    HasFDerivAt H.sphereMap (H.slopeDiff u) (H.slope u) := by
  have he : ‖H.direction (H.slope u)‖ = ⟪u,H.e⟫⁻¹ := by
    rw [H.direction_slope ht,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),hu,mul_one]
  have hn := norm_ne_zero_iff.mp (he.trans_ne (inv_pos.mpr ht).ne')
  have hd : HasFDerivAt H.direction H.F.emb.toContinuousLinearMap (H.slope u) :=
    H.F.emb.toContinuousLinearMap.hasFDerivAt.add_const ((1:ℝ) • H.e)
  have hh := (unit_derivative hn).comp _ hd
  rw [he,inv_inv,show unitize (H.direction (H.slope u)) = u from H.sphere_inverse hu ht] at hh
  exact hh

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem slope_pair (u v : X) (z : Y) :
    ⟪v,H.slopeDiff u z⟫ = ⟪⟪u,H.e⟫ • H.F.proj (tangentProj u v),z⟫ := by
  change ⟪v,⟪u,H.e⟫ • tangentProj u (H.F.emb z)⟫ = _
  rw [real_inner_smul_right,real_inner_smul_left,← tangent_adjoint,
    real_inner_comm (H.F.emb z),← H.F.adj,real_inner_comm (H.F.proj _) z]

end Upper

end Sections
end Paper
end
