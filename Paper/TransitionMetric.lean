module

public import Paper.RadialFlux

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

open Compound Equality
open scoped Bochner.MovingFrame

/-! ## The radial form is the pullback of the normal metric times the speed -/

omit [FiniteDimensional ℝ X]

omit [Nontrivial Y] in
theorem Pair.frame_pairing (H : Pair K L) (t : ℝ) (x : X) :
    (coord R.e.toBasis R.b.toBasis (fderiv ℝ (R.support K L t) x))ᵀ *
      coord R.e.toBasis R.b.toBasis (fderiv ℝ R.u x) = R.interpolate K L (t,x) := by
  ext i j
  rw [inner_matrix,H.support_deriv,H.spatial,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,H.left.contact_symmetric (R.ne_zero _),
    H.right.contact_symmetric (R.ne_zero _),H.left.contact_hessian (R.ne_zero _),
    H.right.contact_hessian (R.ne_zero _)]
  rfl

variable {R}
namespace Cover
variable (h : R.Cover N K L t)
include h

theorem second_pull (hx : x ∈ R.contactDomain (blend K L t) L) :
    R.second (blend K L t) x =
      (R.transition N (blend K L t) x)ᵀ *
        N.interpolate K L (t,R.transfer N (blend K L t) x) *
        R.transition N (blend K L t) x := by
  rw [R.second_entry N.b,radialMatrix,angular,h.tangent hx,h.angular_deriv hx,
    coord_comp _ N.e.toBasis,coord_comp _ N.e.toBasis,Matrix.transpose_mul,
    h.pair.frame_pairing N _ _ |>.symm,transition]
  simp only [Matrix.mul_assoc]

theorem gauss_speed (hx : x ∈ R.contactDomain (blend K L t) L) :
    0 < gap K L (N.u (R.transfer N (blend K L t) x)) :=
  h.pair.gap_on h.time.2 (h.maps hx)

theorem metric_pull (hx : x ∈ R.contactDomain (blend K L t) L) :
    (gap K L (R.normal (blend K L t) x))⁻¹ • R.second (blend K L t) x =
      (R.transition N (blend K L t) x)ᵀ *
        (N.chart K L).R (t,R.transfer N (blend K L t) x) *
        R.transition N (blend K L t) x := by
  have he := h.unit (interior_subset (show R.ray _ _ ∈ interior L from hx))
  rw [h.second_pull hx,h.pair.metric (z:=(t,R.transfer N (blend K L t) x))
    (h.gauss_speed hx),Matrix.mul_smul,Matrix.smul_mul,← he]

theorem positive (hx : x ∈ R.contactDomain (blend K L t) L) :
    ((N.chart K L).R (t,R.transfer N (blend K L t) x)).PosDef := by
  rw [h.pair.metric (h.gauss_speed hx)]
  exact (h.pair.interpolate_pos N (z:=(t,_)) (Ico_subset_Icc_self h.time)).smul
    (inv_pos.mpr (h.gauss_speed hx))

theorem second_positive (hx : x ∈ R.contactDomain (blend K L t) L)
    (he : R.e = N.e) : (R.second (blend K L t) x).PosDef := by
  rw [h.second_pull hx]
  exact congr_pd (h.pair.interpolate_pos N (z:=(t,_)) (Ico_subset_Icc_self h.time))
    (h.transition_unit hx he)

end Cover

end NormalChart
end Paper
end
