module

public import Paper.FiberLine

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

/-! ## Comparison of Hessians along a flat segment by second differences -/

theorem Tube.chord (h : Tube K L T) (hx : x ∈ region K L T) (hy : y ∈ region K L T)
    (hz : z ∈ region K L T) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1)
    (he : z = a • x + b • y) :
    time K L z ≤ a*time K L x+b*time K L y := by
  have hh := add_le_add (mul_le_mul_of_nonneg_left (h.supports hz hx) ha)
    (mul_le_mul_of_nonneg_left (h.supports hz hy) hb)
  rw [← real_inner_smul_right,← real_inner_smul_right,← inner_add_right,
    smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul,← he,sub_self,
    inner_zero_right] at hh
  have ht := congrArg (fun s => s*time K L z) hab
  linarith

theorem Control.compare (h : Control K L T c d M) (hx : x ∈ region K L T)
    (hy : y ∈ region K L T) (hz : z ∈ region K L T) (ha : 0 < a) (hb : 0 ≤ b) (hab : a+b = 1)
    (he : z = a • x+b • y) (hg : gradient K L x = gradient K L z)
    (heq : time K L z = a*time K L x+b*time K L y)
    (hx' : DifferentiableAt ℝ (gradient K L) x) (hz' : DifferentiableAt ℝ (gradient K L) z)
    (w : Y) :
    ⟪fderiv ℝ (gradient K L) z w,w⟫ ≤ a⁻¹*⟪fderiv ℝ (gradient K L) x w,w⟫ := by
  have ht : ⟪fderiv ℝ (gradient K L) z (a • w),a • w⟫ ≤
      a*⟪fderiv ℝ (gradient K L) x w,w⟫ := by
    apply le_of_tendsto_of_tendsto (h.taylor hz hz' _) ((h.taylor hx hx' w).const_mul a)
    have hu (x u : Y) (hx : x ∈ region K L T) :
        ∀ᶠ t : ℝ in 𝓝[>] 0, x+t • u ∈ region K L T := by
      have hh := (along_cont x u).continuousWithinAt (x:=0) (s:=Ioi (0:ℝ)) |>.tendsto
      rw [show along x u 0 = x by simp [along]] at hh
      exact hh.eventually (h.toTube.opened.mem_nhds hx)
    filter_upwards [hu x w hx,hu z (a • w) hz] with t ht hs
    have hl := h.toTube.chord ht hy hs ha.le hb hab (by rw [he]; module)
    rw [remainder,remainder,(h.derivative hz).fderiv,(h.derivative hx).fderiv,
      innerSL_apply_apply,innerSL_apply_apply,real_inner_smul_right,hg,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [hl,heq]
  rw [map_smul,real_inner_smul_left,real_inner_smul_right] at ht
  exact (le_inv_mul_iff₀ ha).mpr (le_of_mul_le_mul_left ht ha)

end Sweep
end Paper
end
