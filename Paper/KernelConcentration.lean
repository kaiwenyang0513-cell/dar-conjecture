module

public import Paper.SmoothRotation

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

/-! ## Concentration of the normalized kernels at the identity -/

theorem mass_lower (h : α < weight b 1) (h₀ : 0 ≤ α) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * α^n ≤ mass b n := by
  let W := {g | α < weight b g}
  have hw : IsOpen W := isOpen_lt continuous_const (weight_cont b)
  have hp := hw.measure_pos (law X) ⟨1,h⟩
  refine ⟨(law X).real W,ENNReal.toReal_pos hp.ne' (measure_ne_top _ _),fun n => ?_⟩
  have hi : Integrable (fun g => weight b g ^ n) (law X) := integrable ((weight_cont b).pow n)
  calc
    _ = ∫ _ in W, α^n ∂law X := by rw [setIntegral_const,smul_eq_mul]
    _ ≤ ∫ g in W, weight b g ^ n ∂law X :=
      setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn hw.measurableSet
        (fun _ hg => pow_le_pow_left₀ h₀ (le_of_lt hg) n)
    _ ≤ _ := setIntegral_le_integral hi
      (Eventually.of_forall fun g => pow_nonneg (weight_pos b g).le n)

theorem decay (ha : 0 ≤ α) (h : α < weight b 1) :
    Tendsto (fun n : ℕ => α^n / mass b n) atTop (𝓝 0) := by
  obtain ⟨β,hβ,hb⟩ := exists_between h
  have hp := ha.trans_lt hβ
  obtain ⟨c,hc,hm⟩ := mass_lower b hb hp.le
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ha hp.le)
    ((div_lt_one hp).mpr hβ)).div_const c
  rw [zero_div] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => div_nonneg (pow_nonneg ha n) (mass_pos b n).le) ?_
  intro n
  change α^n / mass b n ≤ (α / β) ^ n / c
  rw [div_pow,div_div]
  exact div_le_div_of_nonneg_left (pow_nonneg ha n) (by positivity)
    ((mul_comm _ _).le.trans (hm n))

theorem tail_bound (hf : Continuous f) (h₁ : f 1 = 0) (he : 0 < ε) :
    ∃ α M : ℝ, 0 ≤ α ∧ α < weight b 1 ∧ 0 ≤ M ∧ ∀ n : ℕ, ∀ g,
      weight b g ^ n * f g ≤ weight b g ^ n * ε + α^n*M := by
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hm : 0 ≤ M := (norm_nonneg _).trans (hM 1 (mem_univ _))
  have hh : ∃ α, 0 ≤ α ∧ α < weight b 1 ∧ ∀ g, ε ≤ f g → weight b g ≤ α := by
    by_cases hn : {g | ε ≤ f g}.Nonempty
    · obtain ⟨g,hg,hmax⟩ := (isClosed_le continuous_const hf).isCompact.exists_isMaxOn
        hn (weight_cont b).continuousOn
      have hg' : ε ≤ f g := hg
      exact ⟨_,(weight_pos b g).le,maximum b (fun heq => by
        rw [heq,h₁] at hg'; exact (not_le.mpr he) hg'),fun _ hk => hmax hk⟩
    exact ⟨0,le_rfl,weight_pos b 1,fun g hg => (hn ⟨g,hg⟩).elim⟩
  obtain ⟨α,ha,hα,hb⟩ := hh
  refine ⟨α,M,ha,hα,hm,fun n g => ?_⟩
  have hw := pow_nonneg (weight_pos b g).le n
  rcases le_total (f g) ε with h|h
  · exact (mul_le_mul_of_nonneg_left h hw).trans
      (le_add_of_nonneg_right (mul_nonneg (pow_nonneg ha _) hm))
  exact (mul_le_mul (pow_le_pow_left₀ (weight_pos b g).le (hb g h) n)
    ((le_abs_self _).trans (hM g (mem_univ _))) (he.le.trans h) (pow_nonneg ha n)).trans
      (le_add_of_nonneg_left (mul_nonneg hw he.le))

end Rotations

end Sections
end Paper
end
