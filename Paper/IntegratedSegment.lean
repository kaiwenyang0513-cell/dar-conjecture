module

public import Paper.SmoothedInsertion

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

/-! ## Integrating the differential estimate along a line -/

omit [Nontrivial Y] [FiniteDimensional ℝ Y] in
theorem integrated_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f g : ℝ → ℝ} {G : Y → E} (hf : Continuous f) (hg : Continuous g)
    (hf' : ∀ t, 0 ≤ f t) (hg' : ∀ t, 0 ≤ g t)
    (hG : ContDiff ℝ 1 G) (hM : 0 ≤ M) (ht : t ∈ Icc (0:ℝ) 1)
    (h : ∀ s ∈ Icc (0:ℝ) 1, ‖Bochner.part v G (along x v s)‖ ≤
      M * Real.sqrt (f s) * Real.sqrt (g s)) :
    ‖G (along x v t)-G x‖^2 ≤ M^2*(∫ s in (0:ℝ)..t, f s)*(∫ s in Ioc (0:ℝ) t, g s) := by
  let D := fun s => Bochner.part v G (along x v s)
  have hc : Continuous D := ((hG.continuous_fderiv one_ne_zero).clm_apply
    continuous_const).comp (along_cont x v)
  have hd (s : ℝ) : HasDerivAt (G ∘ along x v) (D s) s :=
    ((hG.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s (along_deriv x v s))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hc.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_of_le ht.1,Function.comp_apply,Function.comp_apply,
    show along x v 0 = x by simp [along]] at he
  have hu : IntegrableOn f (Ioc (0:ℝ) t) := (hf.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hv : IntegrableOn g (Ioc (0:ℝ) t) := (hg.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hb := Quadratic.integrated (h:=D) hu hv (Eventually.of_forall hf')
    (Eventually.of_forall hg') hM ((ae_restrict_mem measurableSet_Ioc).mono
      fun s hs => h s ⟨hs.1.le,hs.2.trans ht.2⟩)
  rw [← he,intervalIntegral.integral_of_le ht.1]
  refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq ?_
  rw [mul_pow,mul_pow,Real.sq_sqrt (integral_nonneg hf'),Real.sq_sqrt (integral_nonneg hg')]

end Sweep
end Paper
end
