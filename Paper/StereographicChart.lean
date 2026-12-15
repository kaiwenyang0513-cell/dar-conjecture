module

public import Paper.NormalChart
public import Paper.MissingDirection

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

open ConvexVol.Radial Metric SupportSets CutFamily
open scoped ContDiff
open Sections Sections.SmoothBody Matrix Module
open scoped Matrix.Norms.Operator MatrixOrder
namespace NormalChart
variable {X Y I : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [LinearOrder I] [Fintype I]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] {K L D : Set Y} {i j : I} {x v : X}
    {s t r : ℝ} {z : ℝ × X} {u w : Y}

/-! ## Stereographic coordinates on all the contact normals -/

open DeRham.SphereChart Submodule
variable {e : Y}

omit [FiniteDimensional ℝ Y] in
theorem back_size (he : ‖e‖ = 1) (x : Plane e) :
    ‖(x:Y)-e‖^2 = ‖(x:Y)‖^2+1 := by
  have hv : ⟪e,(x:Y)⟫ = 0 := mem_orthogonal_singleton_iff_inner_right.mp x.property
  rw [norm_sub_sq_real,he,real_inner_comm e,hv]
  ring

omit [FiniteDimensional ℝ Y] in
theorem back_dot (he : ‖e‖ = 1) (x : Plane e) :
    ⟪e,back e x⟫ = 1 - 2 / ‖(x:Y)-e‖^2 := by
  have hv : ⟪e,(x:Y)⟫ = 0 := mem_orthogonal_singleton_iff_inner_right.mp x.property
  rw [back,inner_add_right,real_inner_smul_right,inner_sub_right,hv,real_inner_self_eq_norm_sq,he]
  ring

omit [FiniteDimensional ℝ Y] in
theorem back_unit (he : ‖e‖ = 1) (x : Plane e) : ‖back e x‖ = 1 := by
  have hv : ⟪e,(x:Y)⟫ = 0 := mem_orthogonal_singleton_iff_inner_right.mp x.property
  have hn : 0 < ‖(x:Y)-e‖^2 := by rw [back_size he]; positivity
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [back,norm_add_sq_real,norm_smul,Real.norm_eq_abs,real_inner_smul_right,inner_sub_right,
    hv,real_inner_self_eq_norm_sq,he,mul_pow,sq_abs]
  field_simp
  ring

omit [FiniteDimensional ℝ Y] in
theorem back_lt (he : ‖e‖ = 1) (x : Plane e) : ⟪e,back e x⟫ < ‖back e x‖ := by
  rw [back_unit he,back_dot he,back_size he]
  exact sub_lt_self _ (by positivity)

omit [FiniteDimensional ℝ Y] in
theorem back_inverse (he : ‖e‖ = 1) (x : Plane e) : forward e (back e x) = x := by
  have hn : 0 < 2/‖(x:Y)-e‖^2 := by rw [back_size he]; positivity
  apply Subtype.ext
  refine sub_left_inj.mp (show (forward e (back e x) : Y) - e = (x:Y)-e from ?_)
  rw [vector he (back_lt he x),back_unit he,back_dot he,sub_sub_cancel,one_smul,
    back,add_sub_cancel_left,inv_smul_smul₀ hn.ne']

omit [FiniteDimensional ℝ Y] in
theorem forward_smooth (he : ‖e‖ = 1) (hy : ‖w‖ = 1) (hn : w ≠ e) :
    ContDiffAt ℝ ∞ (forward e) w := by
  have hw := norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero)
  have hh := avoids he hw (by simpa [hy] using hn)
  exact (((contDiffAt_id.norm ℝ hw).sub (innerSL ℝ e).contDiff.contDiffAt).inv
    (sub_pos.mpr hh).ne').smul (Plane e).orthogonalProjectionOnto.contDiff.contDiffAt

def stereographic (he : ‖e‖ = 1) (l : OrthonormalBasis I ℝ (Plane e))
    (b : OrthonormalBasis (Option I) ℝ Y) : NormalChart (Plane e) Y I where
  e := l
  b := b
  pole := e
  pole_unit := he
  u := back e
  unit := back_unit he
  avoid x := fun h => by
    have hh := back_lt he x
    rw [h,real_inner_self_eq_norm_sq,he] at hh
    norm_num at hh
  smooth := back_smooth he
  proj := forward e
  inverse := back_inverse he
  inverse_unit y hy hn := by
    have hh := avoids he (norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero)) (by simpa [hy] using hn)
    rw [DeRham.SphereChart.inverse he hh,hy,inv_one,one_smul]
  proj_smooth _ hy hn := forward_smooth he hy hn

end NormalChart
end Paper
end
