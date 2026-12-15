module

public import Paper.Minimum
public import Paper.Stability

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

/-! ## A uniform tilt error for two-sided shell perturbations

The perturbed compact set does not need to be convex. -/

namespace Laplace
variable {a b c : ℝ} {H I O : Set X}

def Shell (H K : Set X) (a : ℝ) := (1-a) • H ⊆ K ∧ K ⊆ (1+a) • H

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem nested (hh : Window H) (ha : 0 ≤ a) (hb : a ≤ b) :
    a • H ⊆ b • H := by
  rcases (ha.trans hb).eq_or_lt with h|h
  · rw [show a=b by linarith]
  rintro _ ⟨x,hx,rfl⟩
  rw [mem_smul_set_iff_inv_smul_mem₀ h.ne',smul_smul]
  exact hh.convex.smul_mem_of_zero_mem (interior_subset hh.zero) hx
    ⟨by positivity,by rw [inv_mul_le_iff₀ h,mul_one];exact hb⟩

theorem powers (n : ℕ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    (1+a)^n-(1-a)^n ≤ 2*(n:ℝ)*2^n*a := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₀ : 0 ≤ 1-a := sub_nonneg.mpr ha'
    have h₁ : 0 ≤ (1+a)^n-(1-a)^n :=
      sub_nonneg.mpr (pow_le_pow_left₀ h₀ (by linarith) n)
    have h₂ := (mul_le_mul_of_nonneg_right (show 1+a ≤ 2 by linarith) h₁).trans
      (mul_le_mul_of_nonneg_left ih (by norm_num))
    have h₃ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ h₀ (show 1-a ≤ 2 by linarith) n) (show 0 ≤ 2*a by positivity)
    rw [pow_succ,pow_succ,pow_succ,Nat.cast_succ]
    linarith only [h₂,h₃,show 0 ≤ 2^n*a by positivity]

theorem volume_shell (μ : Measure X) [μ.IsAddHaarMeasure] (hh : Window H)
    (ha : 0 ≤ a) (ha' : a ≤ 1) :
    μ.real ((1+a) • H \ (1-a) • H) ≤ 2*d*2^d*μ.real H*a := by
  have h₀ := sub_nonneg.mpr ha'
  rw [measureReal_sdiff (nested hh h₀ (by linarith)) (hh.compact.smul _).measurableSet
    (hh.compact.smul _).measure_lt_top.ne,scaled_volume μ _ (by positivity : 0 ≤ 1+a),
    scaled_volume μ _ h₀,← sub_mul]
  exact (mul_le_mul_of_nonneg_right (powers d ha ha') measureReal_nonneg).trans_eq (by ring)

omit [FiniteDimensional ℝ X] in
theorem int_gap (μ : Measure X) [μ.IsAddHaarMeasure] (hi : IsCompact I)
    (hk : IsCompact K) (ho : IsCompact O) (hik : I ⊆ K) (hko : K ⊆ O)
    {f : X → X} (hf : Continuous f) (hc : 0 ≤ c) (h : ∀ x ∈ O, ‖f x‖ ≤ c) :
    ‖(∫ x in K, f x ∂μ) - (∫ x in I, f x ∂μ)‖ ≤ c*μ.real (O \ I) := by
  rw [← setIntegral_sdiff hi.measurableSet (hf.continuousOn.integrableOn_compact hk) hik]
  exact (norm_setIntegral_le_of_norm_le_const
    ((measure_mono sdiff_subset).trans_lt hk.measure_lt_top) (fun x hx => h _ (hko hx.1))).trans
    (mul_le_mul_of_nonneg_left (measureReal_mono (sdiff_subset_sdiff hko Subset.rfl)
      ((measure_mono sdiff_subset).trans_lt ho.measure_lt_top).ne) hc)

theorem gradient_shell (μ : Measure X) [μ.IsAddHaarMeasure] (hh : Window H) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (a : ℝ), 0 ≤ a → a ≤ 1 → ∀ K : Set X,
      IsCompact K → Shell H K a → ‖grad μ K (tilt μ H)‖ ≤ M*a := by
  let f := fun x => weight (tilt μ H) x • x
  have hf : Continuous f := (weight_cont _).smul continuous_id
  obtain ⟨C,hC⟩ := (hh.compact.smul (2:ℝ)).exists_bound_of_continuousOn hf.continuousOn
  let M := max 0 C
  have hM : 0 ≤ M := le_max_left _ _
  refine ⟨2*M*(2*d*2^d*μ.real H),by positivity,?_⟩
  intro a ha ha' K hk h
  have h₀ := sub_nonneg.mpr ha'
  let I := (1-a) • H
  let O := (1+a) • H
  have hi : I ⊆ H := by simpa using nested hh h₀ (sub_le_self 1 ha)
  have ho : H ⊆ O := by simpa [O] using nested hh zero_le_one (le_add_of_nonneg_right ha)
  have hb : ∀ x ∈ O, ‖f x‖ ≤ M := fun _ hx =>
    (hC _ (nested hh (by positivity : 0 ≤ 1+a) (by linarith) hx)).trans (le_max_right _ _)
  have h₁ := int_gap μ (hh.compact.smul _) hk (hh.compact.smul _) h.1 h.2 hf hM hb
  have h₂ := int_gap μ (hh.compact.smul _) hh.compact (hh.compact.smul _) hi ho hf hM hb
  have hz : (∫ x in H, f x ∂μ) = 0 := grad_zero (best_tilt μ hh)
  rw [hz,zero_sub,norm_neg] at h₂
  change ‖∫ x in K, f x ∂μ‖ ≤ _
  rw [← sub_add_cancel (∫ x in K, f x ∂μ) (∫ x in I, f x ∂μ)]
  refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left (volume_shell μ hh ha ha') hM]

theorem tilt_error [Nontrivial X] (μ : Measure X) [μ.IsAddHaarMeasure] (hh : Window H) :
    ∃ M κ : ℝ, 0 ≤ M ∧ 0 < κ ∧ ∀ a : ℝ, 0 ≤ a → a ≤ 1/2 →
      ∀ K : Set X, IsCompact K → Shell H K a →
        let ξ := tilt μ H
        ‖grad μ K ξ‖ ≤ M*a ∧ 0 ≤ Tilt.mass μ K ξ - psi μ K ∧
        Tilt.mass μ K ξ - psi μ K ≤ ‖grad μ K ξ‖^2/(2*κ) ∧
        ‖grad μ K ξ‖^2/(2*κ) ≤ M^2/(2*κ) * a^2 := by
  obtain ⟨M,hM,hg⟩ := gradient_shell μ hh
  obtain ⟨κ,hκ,h⟩ := uniform_strong μ (hh.smul (show (0:ℝ) < 1/2 by norm_num))
  refine ⟨M,κ,hM,hκ,?_⟩
  intro a ha ha' K hk hs
  have h₁ := hg a ha (by linarith) K hk hs
  have h₂ := (nested hh (by norm_num : (0:ℝ) ≤ 1/2) (show 1/2 ≤ 1-a by linarith)).trans hs.1
  obtain ⟨h₃,h₄⟩ := error hk (h _ hk h₂) hκ (tilt μ H)
  refine ⟨h₁,h₃,h₄,?_⟩
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h₁ 2)
    (by positivity : 0 ≤ 2*κ)).trans_eq (by ring)

end Laplace

end Paper
end
