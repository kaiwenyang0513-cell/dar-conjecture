module

public import Paper.Envelope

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

/-! ## Simultaneous volume coordinates inside and outside the reference body -/
open ConvexVol.Radial
namespace CutFamily

def band (n : ℕ) (T : ℝ) := Ioc ((1-2^n)*T) T

theorem stretch {A T : ℝ} (ha : 0 < A) (hT : 0 < T) (f : ℝ → ℝ) :
    T*(A*(∫ u in Icc (0:ℝ) 1, f (A*u))) =
      ∫ s in Ioc ((1-A)*T) T, f (1-s/T) := by
  have ht : (1-A)*T ≤ T := mul_le_of_le_one_left hT.le (sub_le_self _ ha.le)
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le ht,intervalIntegral.integral_comp_mul_left _ ha.ne',
    smul_eq_mul,mul_inv_cancel_left₀ ha.ne',mul_zero,mul_one]
  have h := intervalIntegral.integral_comp_div (a:=(1-A)*T) (b:=T) (fun v => f (1-v)) hT.ne'
  simpa only [mul_div_cancel_right₀ _ hT.ne',div_self hT.ne',smul_eq_mul,
    intervalIntegral.integral_comp_sub_left,sub_self,sub_sub_cancel] using h.symm

variable [Nontrivial X] {T B : ℝ}

theorem annulus (μ : Measure X) [μ.IsAddHaarMeasure] (hd : Window D) (hT : 0 < T)
    {G : X → ℝ} (hg : Measurable G) (hb : ∀ x ∈ (2:ℝ) • D, ‖G x‖ ≤ B) :
    T * (∫ x in (2:ℝ) • D, G x ∂μ) =
      ∫ x in D, (∫ s in band d T, G (inward d T s • project D x)) ∂μ := by
  have h₂ : (0:ℝ) < 2 := by norm_num
  have hn : d ≠ 0 := Module.finrank_pos.ne'
  let := isFiniteMeasure_restrict.mpr (hd.compact.measure_lt_top (μ:=μ)).ne
  have hm : Measurable (fun x => G ((2:ℝ) • x)) :=
    hg.comp (measurable_const.smul measurable_id)
  have hi : IntegrableOn (fun x => G ((2:ℝ) • x)) D μ := by
    apply Integrable.of_bound hm.aestronglyMeasurable B
    filter_upwards [ae_restrict_mem hd.compact.measurableSet] with x hx
    exact hb _ (smul_mem_smul_set hx)
  have he' : (∫ x in (2:ℝ) • D, G x ∂μ) = 2^d * (∫ x in D, G ((2:ℝ) • x) ∂μ) := by
    rw [μ.setIntegral_comp_smul_of_pos G D h₂,smul_eq_mul,mul_inv_cancel_left₀ (pow_pos h₂ d).ne']
  rw [he',radial_integral μ hd hm hi,← integral_const_mul,← integral_const_mul]
  apply setIntegral_congr_fun hd.compact.measurableSet
  intro x _
  let f := fun u : ℝ => G (u^((d:ℝ)⁻¹) • project D x)
  apply Eq.trans _ (stretch (pow_pos h₂ d) hT f)
  dsimp only
  congr 2
  apply setIntegral_congr_fun measurableSet_Icc
  intro u hu
  change G ((2:ℝ) • u^((d:ℝ)⁻¹) • project D x) = f (2^d*u)
  unfold f
  rw [Real.mul_rpow (pow_nonneg h₂.le _) hu.1,Real.pow_rpow_inv_natCast h₂.le hn,smul_smul]

omit [MeasurableSpace X] [BorelSpace X] in
theorem band_large {R : ℝ} (hr : 0 < R) (hT : R ≤ T) : Ioc (-R) R ⊆ band d T := by
  have h₀ := hr.trans_le hT
  have h : (2:ℝ) ≤ 2^d := by
    simpa using pow_le_pow_right₀ (a:=(2:ℝ)) (by norm_num) (show 1 ≤ d from Module.finrank_pos)
  exact Ioc_subset_Ioc (by linarith only [hT,mul_le_mul_of_nonneg_right h h₀.le]) hT

end CutFamily

end Paper
end
