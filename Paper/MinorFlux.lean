module

public import Paper.MinorCancellation

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped Pointwise RealInnerProductSpace ContDiff NNReal
noncomputable section
namespace Paper
namespace Minors

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    {n m : ℕ} {f g ψ : X → ℝ} {x v w : X} {C : ℝ≥0}

open Equiv
variable (F : Fin (n+1) → X → ℝ) (V : Fin (n+1) → X)
    (σ : Perm (Fin (n+1)))

/-! ## The divergence expression for a minor -/

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

def replaceFirst (g : X → ℝ) : Fin (n+1) → X → ℝ :=
  Fin.cons g fun i => F i.succ

def flux (ψ : X → ℝ) := (ψ * F 0) * tailTerm F V σ

theorem expansion (x : X) :
    minor F V x = ∑ σ, sign σ * (dir (F 0) (V (σ 0)) x * tailTerm F V σ x) := by
  rw [minor,← Matrix.det_transpose,Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Fin.prod_univ_succ]
  rfl

theorem replaced (g : X → ℝ) (x : X) :
    minor (replaceFirst F g) V x = ∑ σ, sign σ * (dir g (V (σ 0)) x * tailTerm F V σ x) := by
  rw [expansion]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [tailTerm,factors,replaceFirst,Fin.cons_zero,Fin.cons_succ]

theorem smooth_first (h : ∀ i, ContDiff ℝ ∞ (F i)) (hg : ContDiff ℝ ∞ g) :
    ∀ i, ContDiff ℝ ∞ (replaceFirst F g i) := by
  intro i
  cases i using Fin.cases with
  | zero => exact hg
  | succ i => simpa only [replaceFirst,Fin.cons_succ] using h i.succ

theorem smooth_flux (h : ∀ i, ContDiff ℝ ∞ (F i)) (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (flux F V σ ψ) := (hψ.mul (h 0)).mul (tail_smooth F V σ h)

theorem derivative_flux (h : ∀ i, ContDiff ℝ ∞ (F i)) (hψ : ContDiff ℝ ∞ ψ) (x : X) :
    dir (flux F V σ ψ) (V (σ 0)) x =
      ψ x * (dir (F 0) (V (σ 0)) x * tailTerm F V σ x) +
      F 0 x * (dir ψ (V (σ 0)) x * tailTerm F V σ x) +
      (ψ x * F 0 x) * ∑ i, crossTerm F V σ i x := by
  have ha := (hψ.differentiable (by simp) x).hasFDerivAt
  have hb := ((h 0).differentiable (by simp) x).hasFDerivAt
  have hc := ((tail_smooth F V σ h).differentiable (by simp) x).hasFDerivAt
  rw [← tail_derivative F V σ h]
  simp only [dir,flux,((ha.mul hb).mul hc).fderiv,add_apply,smul_apply,smul_eq_mul,Pi.mul_apply]
  ring

theorem divergence (h : ∀ i, ContDiff ℝ ∞ (F i)) (hψ : ContDiff ℝ ∞ ψ) (x : X) :
    ψ x * minor F V x + F 0 x * minor (replaceFirst F ψ) V x =
      ∑ σ, sign σ * dir (flux F V σ ψ) (V (σ 0)) x := by
  have he : ∑ σ, sign σ * (∑ i, crossTerm F V σ i x) = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ => cross_cancel F V h i x
  rw [replaced,expansion]
  conv => lhs; rw [← add_zero (_ + _),← mul_zero (ψ x * F 0 x),← he]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [derivative_flux F V σ h hψ]
  simp only [← Finset.mul_sum]
  ring

end Minors
end Paper
end
