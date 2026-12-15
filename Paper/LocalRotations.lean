module

public import Paper.RotationGroup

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

open TopologicalSpace
omit [MeasurableSpace X] [BorelSpace X]

namespace Rotations
open scoped ContDiff

/-! ## A smooth local rotation sending a varying direction to a fixed axis -/

open Submodule Module
variable {v : X}

def mirror (v : X) : OGroup X := Unitary.linearIsometryEquiv.symm (ℝ ∙ v)ᗮ.reflection

theorem mirror_det (hv : v ≠ 0) : (mirror v).val.det = -1 := by
  change LinearMap.det (ℝ ∙ v)ᗮ.reflection.toLinearMap = _
  rw [det_reflection,orthogonal_orthogonal,finrank_span_singleton hv,pow_one]

theorem mirror_smooth (hv : v ≠ 0) (z : X) :
    ContDiffAt ℝ ∞ (fun y => (mirror y).val z) v := by
  have he (y : X) : (mirror y).val z = -((2:ℝ) • ((⟪y,z⟫ / ‖y‖^2) • y) - z) := by
    change (ℝ ∙ y)ᗮ.reflection z = _
    rw [reflection_orthogonal_apply,reflection_singleton_apply]
    norm_num [two_smul]
  simp_rw [he]
  have hh : ContDiffAt ℝ ∞ (fun y : X => ⟪y,z⟫ / ‖y‖^2) v :=
    (contDiffAt_id.inner ℝ contDiffAt_const).div
      ((contDiffAt_id.norm ℝ hv).pow 2) (pow_ne_zero _ (norm_ne_zero_iff.mpr hv))
  exact ((contDiffAt_const.smul (hh.smul contDiffAt_id)).sub contDiffAt_const).neg

def turn (u y z : X) : X := (mirror u).val ((mirror (y - -(‖y‖ • u))).val z)

theorem turn_smooth (hx : x ≠ 0) (hu : x - -(‖x‖ • u) ≠ 0) (z : X) :
    ContDiffAt ℝ ∞ (fun y => turn u y z) x := by
  have hh : ContDiffAt ℝ ∞ (fun y : X => y - -(‖y‖ • u)) x :=
    contDiffAt_id.sub ((contDiffAt_id.norm ℝ hx).smul contDiffAt_const).neg
  have hm := (mirror_smooth hu z).comp x hh
  exact (mirror u).val.contDiff.contDiffAt.comp x hm

theorem turn_rotation (hu : ‖u‖ = 1) (hy : y - -(‖y‖ • u) ≠ 0) :
    ∃ g : GroupOf X, (∀ z, act g z = turn u y z) ∧ act g y = ‖y‖ • u := by
  have hn := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  let g : OGroup X := mirror u * mirror (y - -(‖y‖ • u))
  have hg : g ∈ proper X := by
    change g.val.det = 1
    unfold g
    rw [det_mul,mirror_det hn,mirror_det hy,neg_mul_neg,one_mul]
  refine ⟨⟨g,hg⟩,fun _ => rfl,?_⟩
  change (ℝ ∙ u)ᗮ.reflection ((ℝ ∙ (y - -(‖y‖ • u)))ᗮ.reflection y) = _
  rw [reflection_sub (show ‖y‖ = ‖-(‖y‖ • u)‖ by simp [norm_smul,hu]),
    map_neg,map_smul,reflection_orthogonalComplement_singleton_eq_neg,smul_neg,neg_neg]

end Rotations

end Sections
end Paper
end
