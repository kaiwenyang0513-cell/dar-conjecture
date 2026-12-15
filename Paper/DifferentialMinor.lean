module

public import Paper.Foundation
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped Pointwise RealInnerProductSpace ContDiff NNReal
noncomputable section
namespace Paper
namespace Minors

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    {n m : ℕ} {f g ψ : X → ℝ} {x v w : X} {C : ℝ≥0}

/-! ## Differential minors and one-dimensional integration by parts (§5.1)

Vectors index the columns of the differential. The determinant takes
value one for the empty list. -/

def dir (f : X → ℝ) (v x : X) := fderiv ℝ f x v

def jac (f : Fin n → X → ℝ) (v : Fin n → X) (x : X) :=
  Matrix.of fun i j => dir (f i) (v j) x

def minor (f : Fin n → X → ℝ) (v : Fin n → X) (x : X) := (jac f v x).det

section
omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

theorem smooth_partial (h : ContDiff ℝ ∞ f) (v : X) : ContDiff ℝ ∞ (dir f v) :=
  (h.fderiv_right (by simp)).clm_apply contDiff_const

theorem compact_partial (h : HasCompactSupport f) (v : X) : HasCompactSupport (dir f v) :=
  h.fderiv_apply ℝ v

theorem partial_comm (h : ContDiff ℝ ∞ f) (v w x : X) :
    dir (dir f v) w x = dir (dir f w) v x := by
  have h₂ : Differentiable ℝ (fderiv ℝ f) :=
    (h.fderiv_right (m:=1) (by simp)).differentiable one_ne_zero
  unfold dir
  rw [fderiv_clm_apply (h₂ x) (differentiableAt_const _),
    fderiv_clm_apply (h₂ x) (differentiableAt_const _)]
  simp only [fderiv_const_apply,ContinuousLinearMap.comp_zero,zero_add]
  exact (h.contDiffAt (x:=x)).isSymmSndFDerivAt (by simp) w v

theorem continuous_minor {f : Fin n → X → ℝ} (h : ∀ i, ContDiff ℝ ∞ (f i)) (v : Fin n → X) :
    Continuous (minor f v) :=
  (continuous_matrix fun i j => (smooth_partial (h i) (v j)).continuous).matrix_det

end

theorem integral_partial (h : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (v : X) : ∫ x, dir f v x ∂μ = 0 := by
  have hi := h.continuous.integrable_of_hasCompactSupport (μ:=μ) hc
  have hd := (smooth_partial h v).continuous.integrable_of_hasCompactSupport (μ:=μ)
    (compact_partial hc v)
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ:=μ)
    (f:=fun _ => (1:ℝ)) (g:=f) (v:=v) (by simp) (by simpa only [one_mul] using! hd)
    (by simpa only [one_mul] using hi) (fun _ _ => differentiableAt_const _)
    (fun x _ => h.differentiable (by simp) x)
  simpa [dir] using he

end Minors
end Paper
end
