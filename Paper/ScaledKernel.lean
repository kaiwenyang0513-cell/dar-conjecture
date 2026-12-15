module

public import Paper.SquareNorm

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

/-! ## A compact smooth kernel at variable scale -/

def radius (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem positive (n : ℕ) : 0 < radius n := by unfold radius; positivity
theorem upper (n : ℕ) : radius n ≤ 1 := div_le_self zero_le_one
  (le_add_of_nonneg_left (Nat.cast_nonneg _))
theorem shrink : Tendsto radius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

def mass (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (n : ℕ) :=
  (radius n ^ Module.finrank ℝ X)⁻¹

def scale (n : ℕ) (k : X → ℝ) (x : X) := mass X n * k ((radius n)⁻¹ • x)

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem mass_pos (n : ℕ) : 0 < mass X n := inv_pos.mpr (pow_pos (positive n) _)

theorem unit_scale (μ : Measure X) [μ.IsAddHaarMeasure] (k : X → ℝ) (n : ℕ) :
    (∫ x, scale n k x ∂μ) = ∫ x, k x ∂μ := by
  rw [show scale n k = fun x => mass X n * k ((radius n)⁻¹ • x) from rfl,
    integral_const_mul,μ.integral_comp_inv_smul_of_nonneg k (positive n).le,smul_eq_mul,
    mass,inv_mul_cancel_left₀ (pow_pos (positive _) _).ne']

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem scale_smooth {k : X → ℝ} (h : ContDiff ℝ ∞ k) (n : ℕ) :
    ContDiff ℝ ∞ (scale n k) :=
  contDiff_const.mul (h.comp (contDiff_const.smul contDiff_id))

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem scale_derivative {k : X → ℝ} (h : ContDiff ℝ ∞ k) (n : ℕ) (v x : X) :
    part v (scale n k) x = mass X n * (radius n)⁻¹ * part v k ((radius n)⁻¹ • x) := by
  have he : HasFDerivAt (fun y : X => (radius n)⁻¹ • y)
      ((radius n)⁻¹ • ContinuousLinearMap.id ℝ X) x :=
    (hasFDerivAt_id x).const_smul _
  have hd := ((h.differentiable (by simp) _).hasFDerivAt.comp x he).const_smul (mass X n)
  change (fderiv ℝ (mass X n • (k ∘ (fun y => (radius n)⁻¹ • y))) x) v = _
  rw [hd.fderiv,_root_.smul_apply,comp_apply,_root_.smul_apply,id_apply,map_smul,
    smul_eq_mul,smul_eq_mul,mul_assoc]
  rfl

variable [HasContDiffBump X]

def mollifier (μ : Measure X) (n : ℕ) := scale n ((Minors.kernel 0).normed μ)

omit [FiniteDimensional ℝ X] [BorelSpace X] in
theorem smooth (μ : Measure X) [μ.IsAddHaarMeasure] (n : ℕ) :
    ContDiff ℝ ∞ (mollifier μ n) := scale_smooth (Minors.kernel 0).contDiff_normed _

theorem mass_one (μ : Measure X) [μ.IsAddHaarMeasure] (n : ℕ) :
    ∫ x, mollifier μ n x ∂μ = 1 := (unit_scale μ _ n).trans (ContDiffBump.integral_normed _)

omit [FiniteDimensional ℝ X] [BorelSpace X] in
theorem nonneg (μ : Measure X) [μ.IsAddHaarMeasure] (n : ℕ) (x : X) : 0 ≤ mollifier μ n x :=
  mul_nonneg (mass_pos n).le (ContDiffBump.nonneg_normed _ _)

theorem supported (μ : Measure X) [μ.IsAddHaarMeasure] (n : ℕ) :
    tsupport (mollifier μ n) ⊆ closedBall 0 (radius n) := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  have hh := (mul_ne_zero_iff.mp (show scale n ((Minors.kernel 0).normed μ) x ≠ 0 from hx)).2
  have hu : (radius n)⁻¹ • x ∈ Function.support ((Minors.kernel 0).normed μ) := hh
  rw [ContDiffBump.support_normed_eq,mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (positive _)),inv_mul_lt_iff₀ (positive _)] at hu
  rw [mem_closedBall,dist_zero_right]
  simpa [Minors.kernel] using hu.le

theorem compact (μ : Measure X) [μ.IsAddHaarMeasure] (n : ℕ) :
    HasCompactSupport (mollifier μ n) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (supported _ _)

end Blur
end Paper
end
