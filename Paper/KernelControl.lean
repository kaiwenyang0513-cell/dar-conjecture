module

public import Paper.ConvolutionSquare

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Blur
open Quadratic Bochner Metric ContinuousLinearMap
open scoped Convolution ContDiff
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {f g : X → Y} {x v : X} {r : ℝ} {n : ℕ} {K U : Set X}

variable [HasContDiffBump X]

/-! ## The first moment of the kernel derivative is independent of scale -/

def major (μ : Measure X) (v : X) (n : ℕ) (z : X) :=
  mollifier μ n z + ‖part v (mollifier μ n) z‖ * ‖z‖

omit [FiniteDimensional ℝ X] [BorelSpace X] in
theorem major_cont (μ : Measure X) [μ.IsAddHaarMeasure] (v : X) (n : ℕ) :
    Continuous (major μ v n) :=
  (smooth μ n).continuous.add
    ((((smooth μ n).continuous_fderiv (by simp)).clm_apply continuous_const).norm.mul continuous_norm)

theorem major_compact (μ : Measure X) [μ.IsAddHaarMeasure] (v : X) (n : ℕ) :
    HasCompactSupport (major μ v n) :=
  (compact μ n).add (((compact μ n).fderiv_apply ℝ v).norm.mul_right)

omit [FiniteDimensional ℝ X] [BorelSpace X] in
theorem major_pos (μ : Measure X) [μ.IsAddHaarMeasure] (v : X) (n : ℕ) (z : X) :
    0 ≤ major μ v n z :=
  add_nonneg (nonneg μ n z) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem major_lower (μ : Measure X) [μ.IsAddHaarMeasure] (v : X) (n : ℕ) :
    0 < ∫ z, major μ v n z ∂μ := by
  apply zero_lt_one.trans_le
  rw [← mass_one μ n]
  exact integral_mono ((smooth μ n).continuous.integrable_of_hasCompactSupport (compact μ n))
    ((major_cont μ v n).integrable_of_hasCompactSupport (major_compact μ v n))
    (fun _ => le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

omit [FiniteDimensional ℝ X] [BorelSpace X] in
theorem major_scale (μ : Measure X) [μ.IsAddHaarMeasure] (v : X) (n : ℕ) :
    major μ v n = scale n (major μ v 0) := by
  let k : X → ℝ := (Minors.kernel 0).normed μ
  have hk : ContDiff ℝ ∞ k := (Minors.kernel 0).contDiff_normed
  have he : mollifier μ 0 = k := by
    ext y
    change scale 0 k y = _
    simp [scale,mass,radius]
  funext z
  rw [major,scale,major,he]
  change scale n k z + ‖part v (scale n k) z‖ * ‖z‖ = _
  rw [scale_derivative hk,scale,norm_mul,Real.norm_of_nonneg
    (mul_pos (mass_pos _) (inv_pos.mpr (positive _))).le,norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr (positive n)).le]
  ring

theorem major_mass (μ : Measure X) [μ.IsAddHaarMeasure] (v : X) (n : ℕ) :
    ∫ z, major μ v n z ∂μ = ∫ z, major μ v 0 z ∂μ := by
  rw [major_scale,unit_scale]

end Blur
end Paper
end
