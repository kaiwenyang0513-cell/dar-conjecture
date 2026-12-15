module

public import Paper.BallAverages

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

open Blur Bochner Quadratic
open scoped NNReal
variable [MeasurableSpace Y] [BorelSpace Y] {g f : Y → ℝ} {n : ℕ} {C : ℝ≥0}

namespace Ruling
variable (h : Ruling K L T x v δ)
include h

/-! ## The integrated line estimate for the directional Hessian -/

theorem endpoint (hc : Control K L T a c M) (hf : LipschitzWith C f)
    (he : ∀ y ∈ region K L T, f y = ⟪gradient K L y,v⟫)
    (hn : ∀ r ∈ Icc (0:ℝ) 1, closedBall (along x v r) (Blur.radius n) ⊆ region K L T)
    (hs : s ∈ Icc (0:ℝ) 1) :
    |mix volume n f (along x v s) - ⟪gradient K L x,v⟫| ≤
      (Control.constantGrad T a c M / δ)*(Blur.radius n)^2 := by
  apply nearby_bound hf.continuous
  intro z hz
  have hh : along x v s-z ∈ region K L T := hn s hs (by
    rw [mem_closedBall,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]; exact hz)
  rw [he _ hh]
  exact h.directional hc hs hh hz

theorem integrated (hc : Control K L T a c M)
    (hn : ∀ r ∈ Icc (0:ℝ) 1, closedBall (along x v r) (Blur.radius n) ⊆ region K L T)
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (hst : s ≤ t) :
    (∫ r in s..t, mix volume n (bending K L T v) (along x v r)) ≤
      (2*Control.constantGrad T a c M / δ)*(Blur.radius n)^2 := by
  obtain ⟨C,f,hf,he⟩ := hc.extension v
  have hc' := (mix_smooth (hc.bending_mem v).locallyIntegrable n).continuous.comp (along_cont x v)
  have hd (r) (hr : r ∈ uIcc s t) :
      HasDerivAt (mix volume n f ∘ along x v)
        (mix volume n (bending K L T v) (along x v r)) r := by
    rw [uIcc_of_le hst] at hr
    have h₁ := (mix_smooth (hf.continuous.locallyIntegrable (μ:=volume)) n).differentiable (by simp)
    have h₂ := (h₁ _).hasFDerivAt.comp_hasDerivAt r (along_deriv x v r)
    have h₃ : Minors.dir (mix volume n f) v (along x v r) =
        mix volume n (bending K L T v) (along x v r) := by
      apply Eq.trans (Minors.dir_convolution (μ:=volume) hf
        ((smooth volume n).of_le (by simp)) (compact volume n) v _)
      exact mix_congr (hc.component_deriv he)
        (hn r ⟨hs.1.trans hr.1,hr.2.trans ht.2⟩)
    rw [← h₃]
    exact h₂
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc'.intervalIntegrable _ _),
    Function.comp_apply,Function.comp_apply,mul_div_assoc,mul_assoc]
  linarith only [(abs_le.mp (h.endpoint hc hf he hn hs)).1,
    (abs_le.mp (h.endpoint hc hf he hn ht)).2]

end Ruling

end Sweep
end Paper
end
