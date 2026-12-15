module

public import Paper.RotationAverage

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

/-! ## Vanishing mean displacement -/

theorem mean_zero (hf : Continuous f) (hh : ∀ g, 0 ≤ f g) (h₁ : f 1 = 0) :
    Tendsto (fun n => mean b n f) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨α,M,ha,hα,_,hu⟩ := tail_bound b hf h₁ (half_pos he)
  have ht := (decay b ha hα).mul_const (M * (law X).real univ)
  rw [zero_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos he))] with n hn
  rw [dist_zero_right,Real.norm_of_nonneg (mean_nonneg b n hh)]
  have hi : Integrable (fun g => weight b g ^ n) (law X) :=
    integrable ((weight_cont b).pow n)
  have hl := integral_mono (integrable (((weight_cont b).pow n).mul hf))
    ((hi.mul_const (ε/2)).add (integrable_const (α^n * M))) (hu n)
  change (∫ g, weight b g ^ n * f g ∂law X) ≤
    ∫ g, weight b g ^ n * (ε/2) + α^n * M ∂law X at hl
  rw [integral_add (hi.mul_const _) (integrable_const _),integral_mul_const,integral_const,
    smul_eq_mul] at hl
  calc
    _ ≤ (mass b n)⁻¹ * (mass b n * (ε/2) + (law X).real univ * (α^n * M)) :=
      mul_le_mul_of_nonneg_left hl (inv_pos.mpr (mass_pos b n)).le
    _ = ε/2 + (α^n / mass b n) * (M * (law X).real univ) := by
      rw [mul_add,inv_mul_cancel_left₀ (mass_pos b n).ne',div_eq_mul_inv]
      ring
    _ < ε := (add_lt_add_right hn (ε/2)).trans_eq (add_halves ε)

def displacement (g : GroupOf X) := ‖act g⁻¹ - act 1‖

theorem displacement_cont : Continuous (displacement (X:=X)) :=
  ((act_cont.comp continuous_inv).sub continuous_const).norm

theorem displacement_limit : Tendsto (fun n => mean b n displacement) atTop (𝓝 0) :=
  mean_zero b displacement_cont (fun _ => norm_nonneg _) (by simp [displacement])

theorem displacement_bound (g : GroupOf X) (x : X) :
    ‖act g⁻¹ x - x‖ ≤ displacement g * ‖x‖ :=
  (act g⁻¹ - act 1).le_opNorm x

end Rotations

end Sections
end Paper
end
