module

public import Paper.JointFactor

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
variable {N : NormalChart X Y I}

open WithLp
variable {R : NormalChart X Y I} {a b c : ℝ} {p : ℕ} {A U : Set X} {y : Y}

variable (R : NormalChart X Y I)

variable [Nontrivial Y]

open Equality Compound Sweep
variable {T M : ℝ}

open Sections.Coordinate
variable {J : Type*} [LinearOrder J] [Fintype J] (d : OrthonormalBasis J ℝ Y)
    {β α : Y → Idx J p → ℝ}

/-! ## Spatial component of the joint form in radial coordinates -/

def spatialPull (D : Set Y) (β : Y → Idx J p → ℝ) :=
  pullField R.e.toBasis d.toBasis (R.ray D) β

namespace Track
variable {R} (h : R.Track K L T)
include h

omit [FiniteDimensional ℝ X]

theorem normal_along (hz : z ∈ R.radialSlab K L T) :
    R.normal (blend K L z.1) =ᶠ[𝓝 z.2] Sweep.outward K L ∘ R.ray (blend K L z.1) := by
  have hi := h.toTube.window (h.in_interval hz)
  filter_upwards [(R.contact_open hi L).mem_nhds hz.2] with x hx
  exact (h.normal_path (z:=(z.1,x)) ⟨hz.1,hx⟩).symm

theorem normal_spatial (hz : z ∈ R.radialSlab K L T)
    (hd : DifferentiableAt ℝ (Sweep.gradient K L) (R.path K L z)) :
    fderiv ℝ (R.normal (blend K L z.1)) z.2 =
      (fderiv ℝ (Sweep.outward K L) (R.path K L z)).comp
        (fderiv ℝ (R.ray (blend K L z.1)) z.2) := by
  obtain ⟨a,ha⟩ := h.toTube.ball (h.in_interval hz)
  have hr := (R.ray_C1 (h.toTube.window (h.in_interval hz)) ha).differentiable (by simp) z.2
  exact (h.normal_along hz).fderiv_eq.trans (fderiv_comp _
    (h.toTube.normal_derivative (h.into hz) hd).differentiableAt hr)

theorem restrict_form (hz : z ∈ R.radialSlab K L T)
    (hd : DifferentiableAt ℝ (Sweep.gradient K L) (R.path K L z))
    (he : pullField d.toBasis d.toBasis (Sweep.outward K L) α (R.path K L z) =
      β (R.path K L z)) :
    R.spatialPull d (blend K L z.1) β z.2 = R.radialPull d (blend K L z.1) α z.2 := by
  rw [spatialPull,radialPull,pullField,pullField,h.normal_spatial hz hd,← h.normal_path hz,
    pull_comp _ d.toBasis]
  exact congrArg (pullVector R.e.toBasis d.toBasis _) he.symm

theorem restrict_pairing (hz : z ∈ R.radialSlab K L T)
    (hd : DifferentiableAt ℝ (Sweep.gradient K L) (R.path K L z)) (v w : X) :
    ⟪fderiv ℝ (R.ray (blend K L z.1)) z.2 v,
      fderiv ℝ (R.normal (blend K L z.1)) z.2 w⟫ =
    gap K L (R.normal (blend K L z.1) z.2) *
      ⟪fderiv ℝ (R.ray (blend K L z.1)) z.2 v,
        fderiv ℝ (Sweep.gradient K L) (R.path K L z)
          (fderiv ℝ (R.ray (blend K L z.1)) z.2 w)⟫ := by
  obtain ⟨a,ha⟩ := h.toTube.ball (h.in_interval hz)
  have ht := R.ray_tangent (h.toTube.window (h.in_interval hz)) ha z.2 v
  rw [h.normal_spatial hz hd,(h.toTube.normal_derivative (h.into hz) hd).fderiv,
    h.normal_path hz,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    _root_.smul_apply,real_inner_smul_right,tangent_apply,inner_sub_right,real_inner_smul_right,
    real_inner_comm (R.normal _ _),ht,mul_zero,sub_zero]

end Track

end NormalChart
end Paper
end
