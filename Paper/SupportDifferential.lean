module

public import Paper.SurfaceGeometry
public import Paper.SmoothBodies
public import Paper.SphereDifferential
public import Paper.Contact

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

open ConvexVol.Radial Metric SupportSets CutFamily
open scoped ContDiff
namespace Sections
namespace SmoothBody
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {K L D : Set X} {u v x y : X} {s t r : ℝ}

/-! ## Derivative and symmetry of the support point map -/

theorem contact_scale (h : SmoothBody D) (hu : u ≠ 0) (hs : 0 < s) :
    contact D (s • u) = contact D u :=
  h.contact_eq (smul_ne_zero hs.ne' hu) (by rw [Face.direction h.toSolid hs];exact h.contact_mem hu)

theorem contact_inner (D : Set X) (u v : X) :
    ⟪contact D u,v⟫ = fderiv ℝ (ht D) u v := InnerProductSpace.toDual_symm_apply

theorem contact_hessian (h : SmoothBody D) (hu : u ≠ 0) (v w : X) :
    ⟪fderiv ℝ (contact D) u v,w⟫ = fderiv ℝ (fderiv ℝ (ht D)) u v w := by
  let T := (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv
  have hh := ((h.smooth u hu).fderiv_right (m:=1) (by simp)).differentiableAt one_ne_zero
  have hder := T.toContinuousLinearMap.hasFDerivAt.comp u hh.hasFDerivAt
  rw [show fderiv ℝ (contact D) u =
    T.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ (ht D)) u) from hder.fderiv]
  exact InnerProductSpace.toDual_symm_apply

theorem contact_symmetric (h : SmoothBody D) (hu : u ≠ 0) (v w : X) :
    ⟪fderiv ℝ (contact D) u v,w⟫ = ⟪fderiv ℝ (contact D) u w,v⟫ := by
  rw [h.contact_hessian hu,h.contact_hessian hu]
  exact (h.smooth u hu).isSymmSndFDerivAt (by simp) v w

theorem contact_radial (h : SmoothBody D) (hu : u ≠ 0) :
    fderiv ℝ (contact D) u u = 0 := by
  have he : (fun _ : ℝ => contact D u) =ᶠ[𝓝 0] fun t : ℝ => contact D (u+t • u) := by
    filter_upwards [lt_mem_nhds (by norm_num : (-1:ℝ) < 0)] with t ht
    exact (h.contact_scale hu (show 0 < 1+t by linarith)).symm.trans
      (by rw [add_smul,one_smul])
  exact ((Bochner.rate (h.smooth_contact hu) u).along.congr_of_eventuallyEq he).unique
    (hasDerivAt_const _ _)

theorem tangent_contact (h : SmoothBody D) (hu : u ≠ 0) (w : X) :
    ⟪u,fderiv ℝ (contact D) u w⟫ = 0 := by
  rw [real_inner_comm,h.contact_symmetric hu,h.contact_radial hu,inner_zero_left]

theorem contact_lower (h : SmoothBody D) (hp : Padded D r) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    r * ‖u-v‖^2 ≤ ⟪u-v,contact D u - contact D v⟫ := by
  obtain ⟨hr,C,_,_,_,he⟩ := hp
  obtain ⟨h₁,h₂⟩ := Padded.center_support h.toSolid hr he hu
    (h.contact_mem (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)))
  obtain ⟨h₃,h₄⟩ := Padded.center_support h.toSolid hr he hv
    (h.contact_mem (norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)))
  have h₅ := h₂ _ h₃
  have h₆ := h₄ _ h₁
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_right] at h₅ h₆ ⊢
  linarith

end SmoothBody
end Sections
end Paper
end
