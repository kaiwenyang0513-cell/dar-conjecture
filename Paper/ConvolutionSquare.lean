module

public import Paper.ScaledKernel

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

/-! ## A common mean square estimate for smoothings and commutators -/

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [BorelSpace X] [μ.IsAddHaarMeasure] in
theorem square_average {k h : X → ℝ} (hk : Integrable k μ) (hp : ∀ x, 0 ≤ k x)
    (hm : 0 < ∫ x, k x ∂μ) (h₁ : Integrable (fun x => k x * h x) μ)
    (h₂ : Integrable (fun x => k x * h x ^ 2) μ) :
    (∫ x, k x * h x ∂μ)^2 ≤ (∫ x, k x ∂μ) * ∫ x, k x * h x ^ 2 ∂μ := by
  let M := ∫ x, k x ∂μ
  let a := ∫ x, k x * h x ∂μ
  have hh : 0 ≤ ∫ x, M^2*(k x*h x^2) - (2*M*a)*(k x*h x) + a^2*k x ∂μ := by
    apply integral_nonneg
    intro x
    dsimp only
    simpa only [show k x * (M*h x-a)^2 =
      M^2*(k x*h x^2) - (2*M*a)*(k x*h x) + a^2*k x by ring] using!
      mul_nonneg (hp x) (sq_nonneg (M*h x-a))
  have h₃ : Integrable (fun x => M^2*(k x*h x^2) - (2*M*a)*(k x*h x)) μ :=
    (h₂.const_mul _).sub (h₁.const_mul _)
  rw [integral_add h₃ (hk.const_mul _),
    integral_sub (h₂.const_mul _) (h₁.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul] at hh
  apply le_of_mul_le_mul_left _ hm
  dsimp only [M,a] at hh
  linarith

omit [NormedSpace ℝ Y] [CompleteSpace Y] [NormedSpace ℝ Z] [CompleteSpace Z] in
theorem young {k : X → ℝ} {g : X → Z} (hk : Continuous k) (hs : HasCompactSupport k)
    (hp : ∀ x, 0 ≤ k x) (hm : 0 < ∫ x, k x ∂μ) (hf : MemLp f 2 μ)
    (hg : AEStronglyMeasurable g μ) (hb : ∀ x, ‖g x‖ ≤ ∫ z, k z * ‖f (x-z)‖ ∂μ) :
    MemLp g 2 μ ∧ size μ g ≤ (∫ x, k x ∂μ)^2 * size μ f := by
  have hi := hk.integrable_of_hasCompactSupport (μ:=μ) hs
  have h₂ := Quadratic.integrable hf
  have h₀ := hi.integrable_convolution (lsmul ℝ ℝ) h₂
  have hh := integral_convolution (lsmul ℝ ℝ) hi h₂
  have hl := hf.norm.locallyIntegrable (by norm_num)
  let G := fun x => (∫ z, k z ∂μ) * (k ⋆[lsmul ℝ ℝ, μ] (fun y => ‖f y‖^2)) x
  have hu : ∀ᵐ x ∂μ, ‖g x‖ ^ 2 ≤ G x := by
    filter_upwards with x
    refine (pow_le_pow_left₀ (norm_nonneg _) (hb x) 2).trans ?_
    exact square_average hi hp hm (hs.convolutionExists_left (lsmul ℝ ℝ) hk hl x)
      (hs.convolutionExists_left (lsmul ℝ ℝ) hk h₂.locallyIntegrable x)
  have hG : Integrable G μ := h₀.const_mul _
  refine ⟨(memLp_two_iff_integrable_sq_norm hg).mpr (hG.mono' (hg.norm.pow 2) ?_),
    (size_le hG hu).trans_eq ?_⟩
  · filter_upwards [hu] with x hx
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  unfold G
  rw [integral_const_mul,hh,lsmul_apply,smul_eq_mul,← mul_assoc,← sq]
  rfl

variable [HasContDiffBump X]

def mix (μ : Measure X) (n : ℕ) (f : X → Y) :=
  mollifier μ n ⋆[lsmul ℝ ℝ, μ] f

omit [FiniteDimensional ℝ X] [BorelSpace X] [CompleteSpace Y] in
theorem formula (μ : Measure X) [μ.IsAddHaarMeasure] (n : ℕ) (f : X → Y) (x : X) :
    mix μ n f x = ∫ z, mollifier μ n z • f (x-z) ∂μ := rfl

omit [CompleteSpace Y] in
theorem mix_smooth (hf : LocallyIntegrable f μ) (n : ℕ) : ContDiff ℝ ∞ (mix μ n f) :=
  (compact μ n).contDiff_convolution_left (lsmul ℝ ℝ) (smooth μ n) hf

omit [CompleteSpace Y] in
theorem mix_bound (hf : MemLp f 2 μ) (n : ℕ) :
    MemLp (mix μ n f) 2 μ ∧ size μ (mix μ n f) ≤ size μ f := by
  have he := young (g:=mix μ n f) (smooth μ n).continuous (compact μ n) (nonneg μ n)
    (by rw [mass_one]; exact zero_lt_one) hf
    (mix_smooth (hf.locallyIntegrable (by norm_num)) n).continuous.aestronglyMeasurable (by
      intro x
      rw [formula]
      apply (norm_integral_le_integral_norm _).trans
      simp only [norm_smul,Real.norm_of_nonneg (nonneg μ n _),le_refl])
  rwa [mass_one,one_pow,one_mul] at he

end Blur
end Paper
end
