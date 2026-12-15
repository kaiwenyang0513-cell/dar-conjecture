module

public import Paper.FiberRatio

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

variable [Nontrivial Y] {δ ε : ℝ} {q₀ : ℝ → Y}

namespace Ruling
variable (h : Ruling K L T x v δ)
include h

/-! ## Quadratic smallness of directional derivatives near a flat segment -/

theorem secant (hc : Control K L T a c M) (hs : s ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (-δ) (1+δ)) (hy : along x v s-z ∈ region K L T)
    (hz : ‖z‖ ≤ ε) :
    (t-s) * (⟪gradient K L (along x v s-z),v⟫-⟪gradient K L x,v⟫) ≤
      Control.constantGrad T a c M * ε^2 := by
  let y := along x v s-z
  have hy₀ := h.here hs
  have h₁ := hc.toTube.supports hy (h.inside _ ht)
  have h₂ := hc.toTube.supports (h.inside _ ht) hy
  rw [h.same _ ht,← neg_sub (along x v t),inner_neg_right] at h₂
  have he : along x v t - (along x v s - z) = (t-s) • v + z := by
    unfold along
    module
  have hh : ⟪gradient K L y - gradient K L x,(t-s) • v + z⟫ ≤ 0 := by
    rw [← he,inner_sub_left]
    unfold y
    linarith
  rw [inner_add_right,real_inner_smul_right,inner_sub_left] at hh
  have hl := hc.gradient_lip.dist_le_mul (along x v s-z) hy _ hy₀
  rw [dist_eq_norm,dist_eq_norm (along x v s-z),sub_right_comm,sub_self,zero_sub,
    norm_neg,h.same _ (h.central hs)] at hl
  apply le_trans (b:= -⟪gradient K L y - gradient K L x,z⟫)
  · exact sub_nonpos.mp (by rw [sub_neg_eq_add]; exact hh)
  apply (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_)
  rw [sq,← mul_assoc]
  exact mul_le_mul (hl.trans (mul_le_mul_of_nonneg_left hz (by positivity))) hz (norm_nonneg _)
    (mul_nonneg (by positivity) ((norm_nonneg _).trans hz))

theorem directional (hc : Control K L T a c M) (hs : s ∈ Icc (0:ℝ) 1)
    (hy : along x v s-z ∈ region K L T) (hz : ‖z‖ ≤ ε) :
    |⟪gradient K L (along x v s-z),v⟫-⟪gradient K L x,v⟫| ≤
      (Control.constantGrad T a c M / δ)*ε^2 := by
  have hu := h.secant hc hs (h.ahead hs) hy hz
  have hl := h.secant hc hs (h.behind hs) hy hz
  rw [div_mul_eq_mul_div,le_div_iff₀ h.pos]
  rw [show s+δ-s = δ by ring] at hu
  rw [show s-δ-s = -δ by ring] at hl
  rcases le_total (0:ℝ) (⟪gradient K L (along x v s-z),v⟫-⟪gradient K L x,v⟫) with hh|hh
  · rwa [abs_of_nonneg hh,mul_comm]
  rw [abs_of_nonpos hh,mul_comm,mul_neg]
  rwa [neg_mul] at hl

end Ruling

end Sweep
end Paper
end
