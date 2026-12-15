module

public import Paper.TimeBounds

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

variable [Nontrivial Y]
open scoped NNReal
namespace Control
variable (h : Control K L T a c M)
include h

/-! ## Uniform control of the joint gradient -/

omit [FiniteDimensional ℝ Y] [Nontrivial Y] in
theorem gap_control (u v : Y) : |gap K L u-gap K L v| ≤ (M+M)*‖u-v‖ := by
  have aux (D : Set Y) (hd : Solid D) (ho : ∀ x ∈ D, ‖x‖ ≤ M) (u v : Y) :
      ht D u-ht D v ≤ M*‖u-v‖ := by
    obtain ⟨x,hx,he⟩ := hd.attains u
    have hb := (real_inner_le_norm (u-v) x).trans
      (mul_le_mul_of_nonneg_left (ho x hx) (norm_nonneg _))
    rw [inner_sub_left,he,mul_comm] at hb
    exact (sub_le_sub_left (hd.le v hx) _).trans hb
  have le (u v : Y) : gap K L u-gap K L v ≤ (M+M)*‖u-v‖ := by
    have hh := aux K h.first.toSolid h.outerK v u
    rw [norm_sub_rev] at hh
    unfold gap
    linarith only [hh,aux L h.second.toSolid h.outerL u v]
  refine abs_le.mpr ⟨?_,le u v⟩
  rw [neg_le,neg_sub,norm_sub_rev]
  exact le v u

omit h [Nontrivial Y] [FiniteDimensional ℝ Y] in
def constantGrad (T a c M : ℝ) : ℝ≥0 :=
  Real.toNNReal (((1+(M+M)/c)/c)*((1+c⁻¹*(M+M))/((1-T)*a)))

theorem gradient_lip : LipschitzOnWith (constantGrad T a c M)
    (gradient K L) (region K L T) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hp := h.speed_pos
  have hq := h.size_pos
  have hu := h.toTube.gap_pos hx
  have hv := h.toTube.gap_pos hy
  rw [dist_eq_norm,dist_eq_norm,constantGrad]
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _))
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.normal_bound hx hy) (by positivity))
  have hb : ‖gradient K L y‖ ≤ 1/c := by rw [one_div]; exact h.norm_grad hy
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  apply le_trans (mul_le_mul_of_nonneg_left (h.lower hx) (norm_nonneg _))
  rw [mul_comm,← show ‖gap K L (outward K L x) • (gradient K L x-gradient K L y)‖ =
    gap K L (outward K L x) * ‖gradient K L x-gradient K L y‖ by
      rw [norm_smul,Real.norm_of_nonneg hu.le]]
  rw [smul_sub,gradient,smul_inv_smul₀ hu.ne']
  have he : outward K L x - gap K L (outward K L x) • gradient K L y =
      outward K L x-outward K L y - (gap K L (outward K L x)-gap K L (outward K L y)) •
        gradient K L y := by
    rw [sub_smul,gradient,smul_inv_smul₀ hv.ne']; abel
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  exact (add_le_add_right (mul_le_mul (h.gap_control _ _) hb (norm_nonneg _)
    ((abs_nonneg _).trans (h.gap_control _ _))) _).trans_eq (by ring)

theorem grad_cont (hx : x ∈ region K L T) : ContinuousAt (gradient K L) x :=
  h.gradient_lip.continuousOn.continuousAt (h.toTube.opened.mem_nhds hx)

end Control
end Sweep
end Paper
end
