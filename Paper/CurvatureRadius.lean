module

public import Paper.SupportDifferential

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

/-! ## A ball summand bounds the radius form from below -/

omit [FiniteDimensional ℝ X] in
theorem unit_vec (hu : u ≠ 0) : ‖unitize u‖ = 1 := by
  rw [unitize,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

theorem curvature_lower (h : SmoothBody D) (hp : Padded D r) (hu : ‖u‖ = 1)
    (hv : ⟪u,v⟫ = 0) :
    r * ‖v‖^2 ≤ ⟪v,fderiv ℝ (contact D) u v⟫ := by
  have hn := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  have hu' : unitize u = u := by rw [unitize,hu,inv_one,one_smul]
  have hz : HasDerivAt (fun s : ℝ => unitize (u+s • v)) v 0 := by
    have hh := (unit_derivative hn).hasLineDerivAt v
    rwa [_root_.smul_apply,hu,inv_one,one_smul,hu',tangent_apply,hv,zero_smul,sub_zero] at hh
  let l := fun s : ℝ => u+s • v
  have he : l 0 = u := by simp [l]
  have ht : Tendsto (fun s : ℝ => s⁻¹ • (unitize (l s) - u)) (𝓝[>] 0) (𝓝 v) := by
    simpa only [zero_add,zero_smul,add_zero,hu'] using! hz.tendsto_slope_zero_right
  have hc : Tendsto (fun s : ℝ => s⁻¹ • (contact D (l s) - contact D u))
      (𝓝[>] 0) (𝓝 (fderiv ℝ (contact D) u v)) := by
    simpa only [zero_add,zero_smul,add_zero] using!
      (Bochner.rate (h.smooth_contact hn) v).along.tendsto_slope_zero_right
  refine le_of_tendsto_of_tendsto ((ht.norm.pow 2).const_mul r) (ht.inner hc) ?_
  have hl : Continuous l := by unfold l; fun_prop
  filter_upwards [(hl.continuousAt.eventually (eventually_ne_nhds (he.trans_ne hn))).filter_mono
    nhdsWithin_le_nhds] with s hs
  have hh := h.contact_lower hp (unit_vec hs) hu
  rw [show contact D (unitize (l s)) = contact D (l s) from
    h.contact_scale hs (inv_pos.mpr (norm_pos_iff.mpr hs))] at hh
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left,real_inner_smul_right]
  linarith [mul_le_mul_of_nonneg_left hh (sq_nonneg s⁻¹)]

theorem curvature_pos (h : SmoothBody D) (hu : ‖u‖ = 1) (hv : ⟪u,v⟫ = 0) (hn : v ≠ 0) :
    0 < ⟪v,fderiv ℝ (contact D) u v⟫ := by
  obtain ⟨r,hp⟩ := h.padded
  exact (mul_pos hp.1 (sq_pos_of_pos (norm_pos_iff.mpr hn))).trans_le (h.curvature_lower hp hu hv)

theorem rate_convex [Nontrivial X] (hd : Window D) : ConvexOn ℝ univ (rate D) := by
  refine ⟨convex_univ,fun x _ y _ a b ha hb _ => ?_⟩
  obtain ⟨u,hu,h⟩ := reaches hd (a • x + b • y)
  rw [← h,inner_add_right,real_inner_smul_right,real_inner_smul_right,smul_eq_mul,smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (rate_le hd hu x) ha)
    (mul_le_mul_of_nonneg_left (rate_le hd hu y) hb)

end SmoothBody
end Sections
end Paper
end
