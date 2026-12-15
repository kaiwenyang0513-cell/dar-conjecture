module

public import Paper.WeightedDecrease
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Shift
open Bochner Real
open scoped ContDiff
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X}
    {h : X → ℝ} {x v : X} {s t ε : ℝ}
open scoped NNReal
variable {V : X → X} {E : X ≃ₜ X} {K : Set X}

/-! ## Smooth maps of the form identity plus a small vector field -/

def push (V : X → X) (s : ℝ) (x : X) := x + s • V x
def jac (V : X → X) (s : ℝ) (x : X) : X →L[ℝ] X := 1 + s • fderiv ℝ V x

structure Change (V : X → X) (s : ℝ) (E : X ≃ₜ X) : Prop where
  forward : (E : X → X) = push V s
  inverse : ContDiff ℝ ∞ (E.symm : X → X)
  tangent : ∀ x, HasFDerivAt E (jac V s x) x
  back : ∀ x, fderiv ℝ E.symm (E x) = (jac V s x).inverse

theorem push_diff (hv : ContDiff ℝ ∞ V) (s : ℝ) (x : X) :
    HasFDerivAt (push V s) (jac V s x) x :=
  (hasFDerivAt_id x).add (((hv.differentiable (by simp)) x).hasFDerivAt.const_smul s)

theorem approximate (hv : ContDiff ℝ ∞ V)
    (hs : ∀ x, ‖s • fderiv ℝ V x‖ ≤ 1/2) :
    ApproximatesLinearOn (push V s) (ContinuousLinearMap.id ℝ X) univ (1/2:ℝ≥0) := by
  intro x _ y _
  have h : ∀ x, DifferentiableAt ℝ (s • V) x :=
    fun x => ((hv.differentiable (by simp)) x).const_smul _
  have hd : ∀ x ∈ univ, ‖fderiv ℝ (s • V) x‖ ≤ 1/2 := by
    intro x _
    rw [fderiv_const_smul (hv.differentiable (by simp) x)]
    exact hs x
  have ht := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => h x) hd (convex_univ : Convex ℝ (univ : Set X)) (mem_univ y) (mem_univ x)
  rw [show push V s x - push V s y - ContinuousLinearMap.id ℝ X (x-y) =
    (s • V) x - (s • V) y by simp only [push,ContinuousLinearMap.id_apply,Pi.smul_apply];abel]
  simpa only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using ht

variable [CompleteSpace X]

theorem inverse_change (hv : ContDiff ℝ ∞ V) (hf : (E : X → X) = push V s)
    (hs : ∀ x, ‖s • fderiv ℝ V x‖ ≤ 1/2) : Change V s E := by
  have ht (x : X) : HasFDerivAt E (jac V s x) x := hf.symm ▸ push_diff hv s x
  have he : ContDiff ℝ ∞ (E : X → X) := by
    rw [hf]
    exact contDiff_id.add (contDiff_const.smul hv)
  have hi (x : X) : ∃ L : X ≃L[ℝ] X, (L : X →L[ℝ] X) = jac V s x := by
    have h₀ : ‖-(s • fderiv ℝ V x)‖ < 1 := by rw [norm_neg]; linarith [hs x]
    obtain ⟨z,hz⟩ := isUnit_one_sub_of_norm_lt_one h₀
    exact ⟨ContinuousLinearEquiv.ofUnit z,hz.trans (sub_neg_eq_add _ _)⟩
  refine ⟨hf,contDiff_iff_contDiffAt.mpr fun y => ?_,ht,fun x => ?_⟩
  · obtain ⟨L,hL⟩ := hi (E.symm y)
    have hh := ht (E.symm y)
    rw [← hL] at hh
    exact E.toOpenPartialHomeomorph.contDiffAt_symm (mem_univ y) hh he.contDiffAt
  obtain ⟨L,hL⟩ := hi x
  have hh : HasFDerivAt E (L : X →L[ℝ] X) (E.symm (E x)) := by
    rw [E.symm_apply_apply,hL]
    exact ht _
  rw [← hL,ContinuousLinearMap.inverse_equiv]
  exact (E.toOpenPartialHomeomorph.hasFDerivAt_symm (mem_univ (E x)) hh).fderiv

theorem small (hv : ContDiff ℝ ∞ V) (hk : HasCompactSupport V) :
    ∀ᶠ s in 𝓝 (0:ℝ), ∃ E, Change V s E := by
  obtain ⟨C,hC⟩ := (hk.fderiv ℝ).exists_bound_of_continuous (hv.continuous_fderiv (by simp))
  have h : ∀ᶠ s in 𝓝 (0:ℝ), ‖s‖*C < 1/2 :=
    (continuous_norm.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (show ‖(0:ℝ)‖*C < 1/2 by norm_num))
  filter_upwards [h] with s hs
  have ht (x : X) : ‖s • fderiv ℝ V x‖ ≤ 1/2 := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)).trans hs.le
  let L := ContinuousLinearEquiv.refl ℝ X
  have hu : Subsingleton X ∨ (1/2:ℝ≥0) < ‖(L.symm : X →L[ℝ] X)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial X with h'|h'
    · exact .inl h'
    right
    change (1/2:ℝ≥0) < ‖ContinuousLinearMap.id ℝ X‖₊⁻¹
    rw [ContinuousLinearMap.nnnorm_id]
    norm_num
  let E := ApproximatesLinearOn.toHomeomorph (push V s) (f':=L) (approximate hv ht) hu
  exact ⟨E,inverse_change hv rfl ht⟩

end Shift
end Paper
end
