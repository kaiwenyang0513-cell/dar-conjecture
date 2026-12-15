module

public import Paper.IntegralEstimate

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
namespace Blur
open Bochner Metric ContinuousLinearMap Quadratic
open scoped Convolution NNReal
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] [HasContDiffBump X] {μ : Measure X} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {x v : X} {f g : X → ℝ} {h : X → Y} {n : ℕ} {b c t : ℝ} {U : Set X}

/-! ## Cauchy–Schwarz for a differentiated convolution -/

theorem radial_product (k f g : ℝ) (hk : 0 ≤ k) :
    Real.sqrt (k*f) * Real.sqrt (k*g) = k*Real.sqrt f*Real.sqrt g := by
  rw [Real.sqrt_mul hk,Real.sqrt_mul hk,mul_mul_mul_comm,Real.mul_self_sqrt hk,mul_assoc]

omit [CompleteSpace Y] in
theorem gradient_estimate (μ : Measure X) [μ.IsAddHaarMeasure] :
    ∃ D : ℝ, 0 < D ∧ ∀ (n : ℕ) (v : X), ‖v‖ = 1 → ∀ (x : X) (U : Set X),
      closedBall x (radius n) ⊆ U → ∀ (b : ℝ), 0 ≤ b →
      ∀ (f g : X → ℝ) (h : X → Y), Integrable f μ → Integrable g μ → 0 ≤ᵐ[μ] f → 0 ≤ᵐ[μ] g →
      MemLp h 2 μ → (∀ᵐ y ∂μ, y ∈ U → ‖h y‖ ≤ b * Real.sqrt (f y) * Real.sqrt (g y)) →
      ‖part v (mix μ (fine n) h) x‖ ≤
        (D*b/radius n) * Real.sqrt (mix μ n f x) * Real.sqrt (mix μ n g x) := by
  obtain ⟨D,hD,hk⟩ := derivative_control μ
  refine ⟨D,hD,fun n v hv x U hi b hb f g h hf hg hp hq hh ht => ?_⟩
  have hr := positive n
  rw [derivative hh,formula,formula]
  apply Quadratic.integrated (mix_local_mem hf.locallyIntegrable n x)
    (mix_local_mem hg.locallyIntegrable n x) _ _ (by positivity)
  · filter_upwards [shift_ae ht x] with z hz
    rw [norm_smul,smul_eq_mul,smul_eq_mul,mul_assoc (D*b/_),radial_product _ _ _ (nonneg _ _ _)]
    have he := hk n v z hv
    by_cases hu : mollifier μ n z = 0
    · rw [hu,mul_zero] at he
      rw [hu,zero_mul,zero_mul,mul_zero,le_antisymm he (norm_nonneg _),zero_mul]
    have hl := hz (hi (kernel_support x n hu))
    refine (mul_le_mul he hl (norm_nonneg _) ((norm_nonneg _).trans he)).trans_eq ?_
    ring
  · filter_upwards [shift_ae hp x] with z hz
    exact mul_nonneg (nonneg _ _ _) hz
  filter_upwards [shift_ae hq x] with z hz
  exact mul_nonneg (nonneg _ _ _) hz

end Blur
end Paper
end
