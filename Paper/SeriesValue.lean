module

public import Paper.EntireSeries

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

namespace Moments
open ConvexVol.Volumes

/-! ## Summation under the integral sign and the real slice -/

variable {A B : Set X} {t : ℝ}

omit [FiniteDimensional ℝ X] in
theorem exp_integral (μ : Measure X) [μ.IsAddHaarMeasure] (ha : IsCompact A) (u : Direction X) :
    (∑' j : ℕ, (∫ x in A, (u x)^j ∂μ) / (j.factorial:ℂ)) =
      ∫ x in A, Complex.exp (u x) ∂μ := by
  obtain ⟨R,hR⟩ := ha.exists_bound_of_continuousOn u.continuous.continuousOn
  let F (j : ℕ) (x : X) := (u x)^j / (j.factorial:ℂ)
  have hi (j : ℕ) : IntegrableOn (F j) A μ :=
    ((u.continuous.pow j).div_const _).continuousOn.integrableOn_compact ha
  have hs : Summable fun j => ∫ x in A, ‖F j x‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg (fun x => norm_nonneg _))
      (fun j => ?_) ((Real.summable_pow_div_factorial R).mul_right (μ.real A))
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const ha.measure_lt_top ?_
    intro x hx
    unfold F
    rw [norm_norm,norm_div,norm_pow,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hR x hx) j) (by positivity)
  simp only [← integral_div]
  rw [integral_tsum_of_summable_integral_norm (μ:=μ.restrict A) (F:=F) hi hs]
  apply integral_congr_ae
  filter_upwards with x
  rw [Complex.exp_eq_exp_ℂ]
  exact (NormedSpace.expSeries_div_hasSum_exp (u x)).tsum_eq

variable [Nontrivial X]

theorem value (μ : Measure X) [μ.IsAddHaarMeasure] (ha : Shape A) (hb : Shape B)
    (ht : t ∈ Icc (0:ℝ) 1) (u : Direction X) :
    (series μ A B).sum (1,(t:ℂ),u) =
      ∫ x in mix (1-t) t A B, Complex.exp (u x) ∂μ := by
  rw [series_sum,← exp_integral μ (compact_mix _ _ ha.compact hb.compact)]
  apply tsum_congr
  intro j
  rw [terms,smul_apply,smul_eq_mul,block_apply μ ha hb u j (Nat.add_pos_left Module.finrank_pos _) ht,
    div_eq_mul_inv,mul_comm]

def realDir : X →L[ℝ] Direction X :=
  ((ContinuousLinearMap.compL ℝ X ℝ ℂ) Complex.ofRealCLM).comp (innerSL ℝ)

def slice (p : ℝ × X) : Argument X := (1,p.1,realDir p.2)

omit [MeasurableSpace X] [BorelSpace X] [Nontrivial X] [FiniteDimensional ℝ X] in
theorem slice_analytic (p : ℝ × X) : AnalyticAt ℝ slice p :=
  analyticAt_const.prod (((Complex.ofRealCLM.analyticAt _).comp analyticAt_fst).prod
    ((realDir.analyticAt _).comp analyticAt_snd))

theorem slice_value (μ : Measure X) [μ.IsAddHaarMeasure] (ha : Shape A) (hb : Shape B)
    (ht : t ∈ Icc (0:ℝ) 1) (a : X) :
    Complex.reCLM ((series μ A B).sum (slice (t,a))) =
      Tilt.mass μ (mix (1-t) t A B) a := by
  rw [slice,value μ ha hb ht]
  have he (x : X) : Complex.exp (realDir a x) = ↑(weight a x) :=
    (Complex.ofReal_exp ⟪a,x⟫).symm
  simp only [he,integral_complex_ofReal,Complex.reCLM_apply,Complex.ofReal_re]
  rfl

theorem joint (μ : Measure X) [μ.IsAddHaarMeasure] (ha : Shape A) (hb : Shape B)
    (ht : t ∈ Ioo (0:ℝ) 1) (a : X) :
    AnalyticAt ℝ (fun p : ℝ × X => Tilt.mass μ (mix (1-p.1) p.1 A B) p.2) (t,a) := by
  have h : AnalyticAt ℝ (series μ A B).sum (slice (t,a)) :=
    (entire μ ha hb _).restrictScalars
  refine ((Complex.reCLM.analyticAt _).comp (h.comp (slice_analytic (t,a)))).congr ?_
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (Ioo_mem_nhds ht.1 ht.2)] with p hp
  exact slice_value μ ha hb (Ioo_subset_Icc_self hp) p.2

end Moments

end Paper
end
