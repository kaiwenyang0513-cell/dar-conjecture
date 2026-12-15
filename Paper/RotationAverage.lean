module

public import Paper.KernelConcentration

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {K L D : Set X} {μ : Measure X} [μ.IsAddHaarMeasure]

local notation "d" => Module.finrank ℝ X

namespace Sections
open ConvexVol.Radial Metric SupportSets CutFamily
variable {P Q R : Set X} {s γ ε η a b α β r : ℝ} {N : ℕ} [NeZero N] {U : Rotation X N}
    {u x y z : X}

open TopologicalSpace
omit [MeasurableSpace X] [BorelSpace X]

namespace Rotations
open scoped ContDiff

variable {I : Type*} [Fintype I] (b : OrthonormalBasis I ℝ X)
    {g h : GroupOf X} {f : GroupOf X → ℝ}

/-! ## Normalized positive averages -/

def mean (n : ℕ) (f : GroupOf X → ℝ) := (mass b n)⁻¹ * ∫ g, weight b g ^ n * f g ∂law X

variable (n : ℕ) {k : GroupOf X → ℝ}

theorem mean_mono (hf : Continuous f) (hk : Continuous k) (h : ∀ g, f g ≤ k g) :
    mean b n f ≤ mean b n k := by
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr (mass_pos b n)).le
  apply integral_mono (integrable (((weight_cont b).pow n).mul hf))
    (integrable (((weight_cont b).pow n).mul hk))
  exact fun g => mul_le_mul_of_nonneg_left (h g) (pow_nonneg (weight_pos b g).le n)

theorem mean_add (hf : Continuous f) (hk : Continuous k) :
    mean b n (fun g => f g + k g) = mean b n f + mean b n k := by
  have hi {f : GroupOf X → ℝ} (h : Continuous f) :
      Integrable (fun g => weight b g ^ n * f g) (law X) :=
    integrable (((weight_cont b).pow n).mul h)
  unfold mean
  simp_rw [mul_add]
  rw [integral_add (hi hf) (hi hk),mul_add]

theorem mean_mul (a : ℝ) (f : GroupOf X → ℝ) :
    mean b n (fun g => f g * a) = mean b n f * a := by
  simp only [mean,← mul_assoc,integral_mul_const]

theorem mean_const (a : ℝ) : mean b n (fun _ => a) = a := by
  rw [mean,integral_mul_const]
  exact inv_mul_cancel_left₀ (mass_pos b n).ne' _

theorem mean_nonneg (h : ∀ g, 0 ≤ f g) : 0 ≤ mean b n f :=
  mul_nonneg (inv_pos.mpr (mass_pos b n)).le
    (integral_nonneg fun g => mul_nonneg (pow_nonneg (weight_pos b g).le n) (h g))

theorem mean_abs (hf : Continuous f) (hk : Continuous k) {j : GroupOf X → ℝ}
    (hj : Continuous j) (h : ∀ g, |f g - k g| ≤ j g) :
    |mean b n f - mean b n k| ≤ mean b n j := by
  have h₁ := mean_mono b n hf (hj.add hk) fun g => sub_le_iff_le_add.mp (abs_le.mp (h g)).2
  have h₂ := mean_mono b n hk (hj.add hf) fun g => sub_le_iff_le_add.mp
    (show k g - f g ≤ j g from by linarith only [(abs_le.mp (h g)).1])
  change mean b n f ≤ mean b n (fun g => j g + k g) at h₁
  change mean b n k ≤ mean b n (fun g => j g + f g) at h₂
  rw [mean_add b n hj hk] at h₁
  rw [mean_add b n hj hf] at h₂
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

end Rotations

end Sections
end Paper
end
