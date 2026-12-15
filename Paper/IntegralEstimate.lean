module

public import Paper.KernelRatio

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Quadratic

variable {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {μ : Measure X} {f g : X → ℝ} {h : X → Y} {C : ℝ}

/-! ## An integrated square-root estimate -/

theorem sqrt_size (hf : Integrable f μ) (hp : 0 ≤ᵐ[μ] f) :
    MemLp (fun x => Real.sqrt (f x)) 2 μ ∧
      size μ (fun x => Real.sqrt (f x)) = ∫ x, f x ∂μ := by
  have he : (fun x => ‖Real.sqrt (f x)‖^2) =ᵐ[μ] f := by
    filter_upwards [hp] with x hx
    rw [Real.norm_eq_abs,sq_abs,Real.sq_sqrt hx]
  have hm := Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable
  exact ⟨(memLp_two_iff_integrable_sq_norm hm).mpr (hf.congr he.symm),integral_congr_ae he⟩

theorem integrated (hf : Integrable f μ) (hg : Integrable g μ)
    (hp : 0 ≤ᵐ[μ] f) (hq : 0 ≤ᵐ[μ] g) (hc : 0 ≤ C)
    (hh : ∀ᵐ x ∂μ, ‖h x‖ ≤ C * Real.sqrt (f x) * Real.sqrt (g x)) :
    ‖∫ x, h x ∂μ‖ ≤ C * Real.sqrt (∫ x, f x ∂μ) * Real.sqrt (∫ x, g x ∂μ) := by
  obtain ⟨hu,hu'⟩ := sqrt_size hf hp
  obtain ⟨hv,hv'⟩ := sqrt_size hg hq
  refine (norm_integral_le_of_norm_le ((product hu hv).const_mul C) ?_).trans ?_
  · filter_upwards [hh] with x hx
    simpa only [Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_assoc] using hx
  rw [integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((cauchy hu hv).trans_eq (by rw [hu',hv'])) hc

end Quadratic
end Paper
end
