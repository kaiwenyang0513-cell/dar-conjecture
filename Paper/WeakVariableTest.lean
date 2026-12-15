module

public import Paper.TestStability

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Quadratic

open WithLp
variable {X I : Type*} [MeasurableSpace X] {μ : Measure X} [Fintype I]
    {a b : ℕ → X → I → ℝ} {f g : X → I → ℝ} {C : ℝ} {φ : ℕ → ℕ}

/-! ## Weak convergence against tests that converge strongly -/

theorem Weak.moving_test (h : Weak μ a f) (hg : MemLp g 2 μ)
    (hb : ∀ᶠ n in atTop, MemLp (b n) 2 μ)
    (ht : Tendsto (fun n => size μ (b n - g)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, a n x ⬝ᵥ b n x ∂μ) atTop (𝓝 (∫ x, f x ⬝ᵥ g x ∂μ)) := by
  obtain ⟨C,hC⟩ := h.bounded
  let B := ‖(euclid I).toContinuousLinearMap‖^2
  have hh := (ht.const_mul B).sqrt.const_mul (Real.sqrt (B*C))
  rw [mul_zero,Real.sqrt_zero,mul_zero] at hh
  have hd : Tendsto (fun n => ∫ x, a n x ⬝ᵥ (b n - g) x ∂μ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [hb] with n hn
    rw [← inner_vector (h.each n) (hn.sub hg)]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (vector_bound (h.each n) (hC n))
      (vector_bound (hn.sub hg) le_rfl) (norm_nonneg _) (Real.sqrt_nonneg _))
  have hu := hd.add (h.tests _ hg)
  rw [zero_add] at hu
  apply hu.congr'
  filter_upwards [hb] with n hn
  simp only [Pi.sub_apply,dotProduct_sub]
  rw [integral_sub (dot_mem (h.each n) hn) (dot_mem (h.each n) hg),sub_add_cancel]

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [TopologicalSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X]
    {S : Set X} {A : X → Z →L[ℝ] (I → ℝ)} {D : ℕ → X → Z →L[ℝ] (I → ℝ)}
    {u : X → Z}

theorem restricted_mul (hs : IsCompact S) (hm : MeasurableSet S) (hc : ContinuousOn A S)
    (hu : MemLp u 2 (μ.restrict S)) :
    MemLp (fun x => A x (u x)) 2 (μ.restrict S) := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hc
  exact multiply hu (hc.aestronglyMeasurable hm)
    ((ae_restrict_mem hm).mono fun _ hx => hC _ hx)

theorem Weak.uniform_test (h : Weak μ a f) (hs : IsCompact S) (hm : MeasurableSet S)
    (hc : ContinuousOn A S) (hd : ∀ᶠ i in atTop, ContinuousOn (D i) S)
    (ht : TendstoUniformlyOn D A atTop S) (hu : MemLp u 2 (μ.restrict S)) :
    Tendsto (fun i => ∫ x in S, a i x ⬝ᵥ D i x (u x) ∂μ)
      atTop (𝓝 (∫ x in S, f x ⬝ᵥ A x (u x) ∂μ)) := by
  have hh := restricted_mul hs hm hc hu
  have he := hd.mono fun i hi => restricted_mul hs hm hi hu
  apply (h.restrict hm).moving_test hh he
  unfold size
  rw [← integral_zero (μ:=μ.restrict S) (G:=ℝ)]
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖u x‖^2)
  · exact he.mono fun i hi => (integrable (hi.sub hh)).aestronglyMeasurable
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht 1 zero_lt_one] with i hi
    filter_upwards [ae_restrict_mem hm] with x hx
    have hb := hi x hx
    rw [dist_comm,dist_eq_norm] at hb
    have hw := (D i x - A x).le_of_opNorm_le hb.le (u x)
    rw [_root_.sub_apply,one_mul] at hw
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hw _
  · exact integrable hu
  filter_upwards [ae_restrict_mem hm] with x hx
  have h₁ : Continuous fun D : Z →L[ℝ] (I → ℝ) => D (u x) := continuous_id.clm_apply continuous_const
  have hh' := ((h₁.tendsto _).comp (ht.tendsto_at hx)).sub
    (tendsto_const_nhds (x:=A x (u x)))
  simpa only [Pi.sub_apply,Function.comp_apply,sub_self,norm_zero,zero_pow two_ne_zero] using hh'.norm.pow 2

end Quadratic
end Paper
end
