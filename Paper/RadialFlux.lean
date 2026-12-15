module

public import Paper.TransitionDerivative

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

/-! ## Only the normal component contributes to the swept volume -/

omit [FiniteDimensional ℝ X]

theorem flux (hd : Window D) (hp : Padded D a) (x : X) (v : Y)
    (hv : 0 < ⟪R.normal D x,v⟫) :
    |R.signedVolume v (fun i => fderiv ℝ (R.ray D) x (R.e i))| =
      ⟪R.normal D x,v⟫ * R.area D x := by
  let r := ⟪R.normal D x,v⟫ / ht D (R.normal D x)
  let w := v-r • R.ray D x
  let L := fderiv ℝ (R.ray D) x
  have ha := ht_pos hd (Gauge.normal_ne hd (R.ne_zero x))
  have hw : ⟪R.normal D x,w⟫ = 0 := by
    unfold w
    rw [inner_sub_right,real_inner_smul_right,(R.ray_face hd x).2]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ ha.ne').symm
  let z := R.back D x w
  have hz : L z = w := by
    change ((fderiv ℝ (R.ray D) x).comp (R.back D x)) w = w
    rw [R.right_inverse hd hp,tangent_apply,hw,zero_smul,sub_zero]
  have he : r • R.ray D x + ∑ i, R.e.toBasis.repr z i • L (R.e i) = v := by
    have hh := congrArg L (R.e.toBasis.sum_repr z)
    rw [map_sum] at hh
    simp only [map_smul,OrthonormalBasis.coe_toBasis,hz] at hh
    rw [hh]
    exact add_sub_cancel _ _
  have hm := R.columns_backward (R.ray D x) (fun i => L (R.e i)) r (R.e.toBasis.repr z)
  rw [he] at hm
  rw [hm,abs_mul,R.ray_volume hd hp,abs_of_pos (show 0 < r from div_pos hv ha),area]
  unfold r
  ring

omit [Nontrivial Y] in
theorem Pair.mass_eq (H : Pair K L) (t : ℝ) (x : X) :
    R.mass K L (t,x) =
      |R.signedVolume (speed K L (R.u x)) (fun i => fderiv ℝ (R.support K L t) x (R.e i))| := by
  have he : (fun i : Option I => i.elim (speed K L (R.u x))
      (fun j => fderiv ℝ (R.support K L t) x (R.e j))) =
      fun i => (R.chart K L).vel i (t,x) := by
    funext i
    cases i with
    | none => exact (H.velocity R (t,x)).symm
    | some i => exact H.support_deriv R t x _
  rw [signedVolume,he]
  rfl

variable {R}

theorem Cover.change_area (h : R.Cover N K L t) (hx : x ∈ R.contactDomain (blend K L t) L)
    (he : R.e = N.e) (hb : R.b = N.b) :
    |(fderiv ℝ (R.transfer N (blend K L t)) x).det| *
      N.mass K L (t,R.transfer N (blend K L t) x) =
      gap K L (R.normal (blend K L t) x) * R.area (blend K L t) x := by
  let D := blend K L t
  let z := R.transfer N D x
  let V := speed K L (N.u z)
  let W (i : I) := fderiv ℝ (N.support K L t) z (N.e i)
  have h₁ : R.ray D x ∈ L := interior_subset (show R.ray _ _ ∈ interior L from hx)
  have hu : ⟪R.normal D x,V⟫ = gap K L (R.normal D x) := by
    change ⟪_,speed K L (N.u (R.transfer N _ _))⟫ = _
    rw [h.unit h₁]
    exact h.pair.speed_pairing (Gauge.normal_ne h.window (R.ne_zero x))
  have hv := h.gap_pos h₁
  obtain ⟨a,ha⟩ := h.smooth.padded
  have hh := R.flux h.window ha x V (hu.trans_gt hv)
  have hh' := R.spatial_chain V W (R.transition N D x)
  simp_rw [h.columns_eq hx] at hh
  have hb' : R.signedVolume V W = N.signedVolume V W := by
    unfold signedVolume columns
    rw [hb]
  have hdet : (R.transition N D x).det = (fderiv ℝ (R.transfer N D) x).det := by
    rw [transition,he,coord,LinearMap.det_toMatrix]
  rw [hh',abs_mul,hb',hdet,mul_comm,hu] at hh
  rw [h.pair.mass_eq N]
  exact hh

end NormalChart
end Paper
end
