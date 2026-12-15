module

public import Paper.MinorFlux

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

/-! ## Stokes' identity for a differential minor against a compactly supported test -/

section
omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

theorem vanish (hx : x ∉ tsupport ψ) : minor (replaceFirst F ψ) V x = 0 := by
  rw [replaced]
  exact Finset.sum_eq_zero fun σ _ => by simp [dir,fderiv_of_notMem_tsupport ℝ hx]

theorem compact_first (hc : HasCompactSupport ψ) :
    HasCompactSupport (minor (replaceFirst F ψ) V) := by
  apply HasCompactSupport.of_support_subset_isCompact hc
  exact fun x hx => by_contradiction fun hn => hx (vanish F V hn)

theorem compact_flux (hc : HasCompactSupport ψ) :
    HasCompactSupport (flux F V σ ψ) :=
  HasCompactSupport.mul_right (HasCompactSupport.mul_right hc)

end

theorem smooth_stokes (h : ∀ i, ContDiff ℝ ∞ (F i)) (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) :
    (∫ x, ψ x * minor F V x ∂μ) = - ∫ x, F 0 x * minor (replaceFirst F ψ) V x ∂μ := by
  have hi : Integrable (fun x => ψ x * minor F V x) μ :=
    (hψ.continuous.mul (continuous_minor h V)).integrable_of_hasCompactSupport hc.mul_right
  have hj : Integrable (fun x => F 0 x * minor (replaceFirst F ψ) V x) μ :=
    ((h 0).continuous.mul (continuous_minor (smooth_first F h hψ) V)).integrable_of_hasCompactSupport
      (compact_first F V hc).mul_left
  have hk (σ : Perm (Fin (n+1))) :
      Integrable (fun x => sign σ * dir (flux F V σ ψ) (V (σ 0)) x) μ :=
    ((smooth_partial (smooth_flux F V σ h hψ) _).continuous.integrable_of_hasCompactSupport
      (compact_partial (compact_flux F V σ hc) _)).const_mul _
  rw [eq_neg_iff_add_eq_zero,← integral_add hi hj]
  simp_rw [divergence F V h hψ]
  rw [integral_finsetSum _ fun σ _ => hk σ]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [integral_const_mul,integral_partial (smooth_flux F V σ h hψ)
    (compact_flux F V σ hc),mul_zero]

end Minors
end Paper
end
