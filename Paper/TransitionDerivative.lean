module

public import Paper.GaussTransition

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

open Equality Compound

/-! ## Differentiating the radial-to-normal transition -/

omit [Nontrivial Y] [FiniteDimensional ℝ X] in
theorem Pair.support_smooth (H : Pair K L) (t : ℝ) : ContDiff ℝ ∞ (R.support K L t) :=
  (H.position_smooth R).comp (contDiff_const.prodMk contDiff_id)

omit [Nontrivial Y] [FiniteDimensional ℝ X] in
theorem Pair.support_deriv (H : Pair K L) (t : ℝ) (x v : X) :
    fderiv ℝ (R.support K L t) x v = Bochner.part (0,v) (R.position K L) (t,x) := by
  have hd := ((H.position_smooth R).differentiable (by simp) (t,x)).hasFDerivAt.comp x
    ((hasFDerivAt_const t x (𝕜:=ℝ)).prodMk (hasFDerivAt_id (𝕜:=ℝ) x))
  exact congrArg (fun L : X →L[ℝ] Y => L v) (show fderiv ℝ (R.support K L t) x = _
    from hd.fderiv)

def transition (N : NormalChart X Y I) (D : Set Y) (x : X) :=
  coord R.e.toBasis N.e.toBasis (fderiv ℝ (R.transfer N D) x)

variable {R}
namespace Cover
variable (h : R.Cover N K L t)
include h
omit [FiniteDimensional ℝ X]

theorem forward (hx : x ∈ R.contactDomain (blend K L t) L) :
    ContDiffAt ℝ ∞ (R.transfer N (blend K L t)) x :=
  h.smooth_at (interior_subset (show R.ray _ _ ∈ interior L from hx))

theorem tangent (hx : x ∈ R.contactDomain (blend K L t) L) :
    fderiv ℝ (R.ray (blend K L t)) x =
      (fderiv ℝ (N.support K L t) (R.transfer N (blend K L t) x)).comp
        (fderiv ℝ (R.transfer N (blend K L t)) x) := by
  have he : R.ray (blend K L t) =ᶠ[𝓝 x] N.support K L t ∘ R.transfer N (blend K L t) :=
    ((R.contact_open h.window L).eventually_mem hx).mono fun y hy =>
      (h.identity (interior_subset (show R.ray _ _ ∈ interior L from hy))).symm
  rw [he.fderiv_eq,fderiv_comp x ((h.pair.support_smooth N t).differentiable (by simp) _)
    ((h.forward hx).differentiableAt (by simp))]

theorem inverse_deriv (hx : x ∈ R.contactDomain (blend K L t) L) :
    Function.Injective (fderiv ℝ (R.transfer N (blend K L t)) x) := by
  obtain ⟨a,ha⟩ := h.smooth.padded
  have hh := R.ray_immersive h.window ha x
  rw [h.tangent hx] at hh
  exact fun _ _ he => hh (congrArg (fderiv ℝ (N.support K L t)
    (R.transfer N (blend K L t) x)) he)

theorem transition_unit (hx : x ∈ R.contactDomain (blend K L t) L) (he : R.e = N.e) :
    IsUnit (R.transition N (blend K L t) x) := by
  let : FiniteDimensional ℝ X := Module.Finite.of_basis R.e.toBasis
  rw [transition,he,coord,Matrix.isUnit_iff_isUnit_det,LinearMap.det_toMatrix,
    isUnit_iff_ne_zero,Ne,LinearMap.det_eq_zero_iff_ker_ne_bot]
  exact not_not.mpr (LinearMap.ker_eq_bot.mpr (h.inverse_deriv hx))

theorem angular_deriv (hx : x ∈ R.contactDomain (blend K L t) L) :
    fderiv ℝ (R.normal (blend K L t)) x =
      (fderiv ℝ N.u (R.transfer N (blend K L t) x)).comp
        (fderiv ℝ (R.transfer N (blend K L t)) x) := by
  have he : R.normal (blend K L t) =ᶠ[𝓝 x] N.u ∘ R.transfer N (blend K L t) :=
    ((R.contact_open h.window L).eventually_mem hx).mono fun y hy =>
      (h.unit (interior_subset (show R.ray _ _ ∈ interior L from hy))).symm
  rw [he.fderiv_eq,fderiv_comp x (N.smooth.differentiable (by simp) _)
    ((h.forward hx).differentiableAt (by simp))]

theorem columns_eq (hx : x ∈ R.contactDomain (blend K L t) L) (j : I) :
    fderiv ℝ (R.ray (blend K L t)) x (R.e j) =
      ∑ i, R.transition N (blend K L t) x i j •
        fderiv ℝ (N.support K L t) (R.transfer N (blend K L t) x) (N.e i) := by
  simp only [h.tangent hx,ContinuousLinearMap.comp_apply,transition,coord_apply]
  exact (congrArg (fderiv ℝ (N.support K L t) (R.transfer N (blend K L t) x))
    (N.e.toBasis.sum_repr (fderiv ℝ (R.transfer N (blend K L t)) x (R.e j)))).symm.trans
      (by rw [map_sum]; simp only [map_smul]; rfl)

end Cover

end NormalChart
end Paper
end
