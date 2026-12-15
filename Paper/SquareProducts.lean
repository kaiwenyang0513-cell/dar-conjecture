module

public import Paper.VariableMultiplier

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Quadratic
open scoped ContDiff
variable {X Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [MeasurableSpace X] {μ : Measure X} {f g : X → Y} {a : ℕ → X → Y} {b : ℕ → X → Z}

/-! ## Products of two square integrable factors -/

omit [NormedSpace ℝ Y] [NormedSpace ℝ Z]

theorem product {g : X → Z} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => ‖f x‖ * ‖g x‖) μ := hf.norm.integrable_mul hg.norm

theorem cauchy {g : X → Z} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ Real.sqrt (size μ f) * Real.sqrt (size μ g) := by
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ)
    (f:=fun x => ‖f x‖) (g:=fun x => ‖g x‖) Real.HolderConjugate.two_two
    (Eventually.of_forall (fun _ => norm_nonneg _)) (Eventually.of_forall (fun _ => norm_nonneg _))
    (by simpa using hf.norm) (by simpa using hg.norm)
  simpa [Real.sqrt_eq_rpow,one_div,size] using hh

theorem Small.restrict (h : Small μ a) (S : Set X) : Small (μ.restrict S) a := by
  refine ⟨fun n => (h.1 n).restrict _,?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.2 (fun _ => pos _ _)
    (fun n => setIntegral_le_integral (integrable (h.1 n)) (Eventually.of_forall fun _ => sq_nonneg _))

theorem Small.dominated (h : Small μ a) {C : ℝ} (h₁ : ∀ n, MemLp (b n) 2 μ)
    (h₂ : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖b n x‖ ≤ C * ‖a n x‖) : Small μ b := by
  refine ⟨h₁,?_⟩
  have hu := h.2.const_mul (C^2)
  rw [mul_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => pos _ _) (h₂.mono fun n hn => size_mono (h.1 n) hn)

theorem Small.congr {b : ℕ → X → Y} (h : Small μ a) (he : ∀ n, a n =ᵐ[μ] b n) :
    Small μ b := by
  refine ⟨fun n => (h.1 n).ae_eq (he n),?_⟩
  apply h.2.congr'
  filter_upwards with n
  exact integral_congr_ae ((he n).mono fun _ hx => by simp only [hx])

theorem Small.against {g : X → Z} (h : Small μ a) (hg : MemLp g 2 μ) :
    Tendsto (fun n => ∫ x, ‖a n x‖ * ‖g x‖ ∂μ) atTop (𝓝 0) := by
  have ht := h.2.sqrt.mul_const (Real.sqrt (size μ g))
  rw [Real.sqrt_zero,zero_mul] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun n => cauchy (h.1 n) hg)

end Quadratic
end Paper
end
