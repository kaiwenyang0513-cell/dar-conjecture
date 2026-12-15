module

public import Paper.BandFiber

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

open Equality Sections.Windows
namespace Sweep
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {K L D : Set Y} {a b c d s t r T M : ℝ} {u v w x y z : Y}
    {P Z : ℕ → Set Y} {q : ℕ → Y} {τ : ℕ → ℝ}

/-! ## Recovering the derivative of the joint gradient from the unit normal -/

def correction (K L : Set Y) (u v : Y) : Y →L[ℝ] Y :=
  (gap K L u)⁻¹ • (ContinuousLinearMap.id ℝ Y -
    (gap K L u)⁻¹ • (innerSL ℝ v).smulRight u)

omit [FiniteDimensional ℝ Y] in
theorem correct (hg : 0 < gap K L u) (hv : ⟪u,v⟫ = gap K L u) (hw : ⟪w,v⟫ = 0) :
    correction K L u v (gap K L u • tangentProj u w) = w := by
  have he : ⟪v,tangentProj u w⟫ = -⟪u,w⟫ * gap K L u := by
    rw [tangent_apply,inner_sub_right,real_inner_smul_right,real_inner_comm w v,hw,
      real_inner_comm u v,hv,zero_sub,neg_mul]
  rw [correction,_root_.smul_apply,map_smul,inv_smul_smul₀ hg.ne',_root_.sub_apply,
    ContinuousLinearMap.id_apply,_root_.smul_apply,ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply,he,smul_smul,mul_left_comm,inv_mul_cancel₀ hg.ne',mul_one,neg_smul,sub_neg_eq_add,
    tangent_apply,sub_add_cancel]

variable [Nontrivial Y]

theorem Tube.unitize_grad (h : Tube K L T) (hx : x ∈ region K L T) :
    ‖gradient K L x‖ = (gap K L (outward K L x))⁻¹ ∧ unitize (gradient K L x) = outward K L x := by
  have he : ‖gradient K L x‖ = (gap K L (outward K L x))⁻¹ := by
    rw [gradient,norm_smul,h.unit hx,mul_one,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (h.gap_pos hx))]
  exact ⟨he,by rw [unitize,he,gradient,inv_smul_smul₀ (inv_ne_zero (h.gap_pos hx).ne')]⟩

theorem Tube.normal_derivative (h : Tube K L T) (hx : x ∈ region K L T)
    (hd : DifferentiableAt ℝ (gradient K L) x) :
    HasFDerivAt (outward K L) ((gap K L (outward K L x) • tangentProj (outward K L x)).comp
      (fderiv ℝ (gradient K L) x)) x := by
  obtain ⟨hn,he⟩ := h.unitize_grad hx
  have ht := unit_derivative (norm_ne_zero_iff.mp
    (hn.trans_ne (inv_ne_zero (h.gap_pos hx).ne')))
  rw [hn,he,inv_inv] at ht
  exact (ht.comp _ hd.hasFDerivAt).congr_of_eventuallyEq
    (eventually_of_mem (h.opened.mem_nhds hx) fun y hy => (h.unitize_grad hy).2.symm)

theorem Control.corrected (h : Control K L T a c M) (hx : x ∈ region K L T)
    (hd : DifferentiableAt ℝ (gradient K L) x)
    (hv : ⟪outward K L x,v⟫ = gap K L (outward K L x))
    (hz : fderiv ℝ (gradient K L) x v = 0) :
    (correction K L (outward K L x) v).comp (fderiv ℝ (outward K L) x) =
      fderiv ℝ (gradient K L) x := by
  rw [(h.toTube.normal_derivative hx hd).fderiv]
  ext w
  exact correct (w:=fderiv ℝ (gradient K L) x w) (h.toTube.gap_pos hx) hv (by rw [h.symmetry hx hd,hz,inner_zero_left])

end Sweep
end Paper
end
