module

public import Paper.ConvolvedDerivative

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped Pointwise RealInnerProductSpace ContDiff NNReal
noncomputable section
namespace Paper
namespace Minors

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    {n m : ℕ} {f g ψ : X → ℝ} {x v w : X} {C : ℝ≥0}

open ContinuousLinearMap
open scoped Convolution

/-! ## Smooth approximation of a Lipschitz component and its differential -/

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem dir_bound (hf : LipschitzWith C f) (v x : X) : ‖dir f v x‖ ≤ (C:ℝ) * ‖v‖ :=
  ((fderiv ℝ f x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg _))

omit [FiniteDimensional ℝ X] in
theorem dir_measurable (f : X → ℝ) (v : X) : Measurable (dir f v) := by
  have hc : Continuous (fun T : X →L[ℝ] ℝ => T v) := continuous_id.clm_apply continuous_const
  exact hc.measurable.comp (measurable_fderiv ℝ f)

theorem dir_local (hf : LipschitzWith C f) (v : X) : LocallyIntegrable (dir f v) μ := by
  rw [locallyIntegrable_iff]
  intro K hK
  exact IntegrableOn.of_bound hK.measure_lt_top (dir_measurable _ _).aestronglyMeasurable _
    (Eventually.of_forall (dir_bound hf v))

def kernel (n : ℕ) : ContDiffBump (0:X) :=
  ⟨(1/((n:ℝ)+1))/2,1/((n:ℝ)+1),by positivity,half_lt_self (by positivity)⟩

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem shrink : Tendsto (fun n => (kernel (X:=X) n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

variable [HasContDiffBump X]

def smooth (μ : Measure X) (n : ℕ) (f : X → ℝ) :=
  (kernel n).normed μ ⋆[lsmul ℝ ℝ, μ] f

theorem smooth_all (hf : Continuous f) (n : ℕ) : ContDiff ℝ ∞ (smooth μ n f) :=
  (kernel n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
    (kernel n).contDiff_normed hf.locallyIntegrable

theorem smooth_limit (hf : Continuous f) (x : X) :
    Tendsto (fun n => smooth μ n f x) atTop (𝓝 (f x)) :=
  ContDiffBump.convolution_tendsto_right_of_continuous shrink hf x

theorem smooth_error (hf : LipschitzWith C f) (x : X) (n : ℕ) :
    dist (smooth μ n f x) (f x) ≤ C * (kernel (X:=X) n).rOut := by
  apply ContDiffBump.dist_normed_convolution_le hf.continuous.aestronglyMeasurable
  intro y hy
  exact (hf.dist_le_mul _ _).trans
    (mul_le_mul_of_nonneg_left (mem_ball.mp hy).le (by positivity))

theorem smooth_dir (hf : LipschitzWith C f) (v x : X) (n : ℕ) :
    dir (smooth μ n f) v x = smooth μ n (dir f v) x :=
  dir_convolution hf (kernel n).contDiff_normed (kernel n).hasCompactSupport_normed _ _

theorem smooth_ae (hf : LipschitzWith C f) (v : X) :
    ∀ᵐ x ∂μ, Tendsto (fun n => dir (smooth μ n f) v x) atTop (𝓝 (dir f v x)) := by
  simp_rw [smooth_dir hf]
  apply ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (K:=2) (φ:=kernel) shrink _ (dir_local hf v)
  filter_upwards with n
  simp only [kernel]
  linarith

end Minors
end Paper
end
