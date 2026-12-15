module

public import Paper.ContactFamily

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

namespace Growth
open Scalar Real
variable {s a b c p q L₁ A B C J δ γ t : ℝ} {n l : ℕ}

/-! ## The coefficient at small positive times and the final limit at T -/

/-- Here l = n - p, the number of slots not occupied by the form. -/
def gain (l : ℕ) (δ γ t : ℝ) :=
  (1-t)^l + ((l:ℝ)+δ)/γ*t*(1-t)^(l-1)

theorem gain_zero (l : ℕ) (δ γ : ℝ) : gain l δ γ 0 = 1 := by simp [gain]

theorem gain_deriv (l : ℕ) (δ : ℝ) (hγ : 0 < γ) :
    HasDerivAt (gain l δ γ) ((δ-l*(γ-1))/γ) 0 := by
  have h := (hasDerivAt_id' (0:ℝ)).const_sub 1
  have h' := (h.pow l).add (((hasDerivAt_id' _).const_mul (((l:ℝ)+δ)/γ)).mul (h.pow (l-1)))
  convert h' using 1 <;> try rfl
  simp only [Pi.pow_apply,sub_zero,one_pow,mul_one,mul_zero,zero_mul,add_zero]
  field_simp
  ring

theorem strict_gain (hγ : 0 < γ) (h : (l:ℝ)*(γ-1) < δ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 1 < gain l δ γ t := by
  have ht := (gain_deriv l δ hγ).tendsto_slope_zero_right
  have hp := div_pos (sub_pos.mpr h) hγ
  filter_upwards [ht.eventually (lt_mem_nhds hp),self_mem_nhdsWithin] with t ht' ht''
  change 0 < _ at ht'
  rw [smul_eq_mul,zero_add,gain_zero,inv_mul_eq_div] at ht'
  rw [lt_div_iff₀ (show 0 < t from ht''),zero_mul] at ht'
  exact sub_pos.mp ht'

variable {N : ℕ} [NeZero N] {U : Rotation X N} {ε : ℝ}

theorem strict_for_degree (h : Admissible U K L D s γ ε) (hl : l ≤ d-1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 1 < gain l (margin s K L) γ t :=
  strict_gain (zero_lt_one.trans h.dilation)
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (sub_nonneg.mpr h.dilation.le)).trans_lt h.slack)

theorem gain_cont (l : ℕ) (δ γ : ℝ) : Continuous (gain l δ γ) := by
  unfold gain
  fun_prop

theorem end_limit {T H : ℝ} (hT : T ∈ Ioo (0:ℝ) 1) (hH : 0 < H)
    (h : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      gain l δ γ t * H ≤ ((1-t)/(1-T))^l * H) : gain l δ γ T ≤ 1 := by
  have hc : Continuous (fun t => ((1-t)/(1-T))^l) := by fun_prop
  let S := {t | ((1-t)/(1-T))^l < gain l δ γ t}
  have ho : IsOpen S := isOpen_lt hc (gain_cont _ _ _)
  by_contra! he
  have ht : T ∈ S := by
    change ((1-T)/(1-T))^l < _
    rwa [div_self (sub_pos.mpr hT.2).ne',one_pow]
  have hn : (S ∩ Ioo 0 T).Nonempty := by
    have h₁ : ∀ᶠ t in 𝓝[<] T, t ∈ S := mem_nhdsWithin_of_mem_nhds (ho.mem_nhds ht)
    have h₂ : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo 0 T := Ioo_mem_nhdsLT hT.1
    obtain ⟨t,h₁,h₂⟩ := (h₁.and h₂).exists
    exact ⟨t,h₁,h₂⟩
  obtain ⟨t,ht',he'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    ((ho.inter isOpen_Ioo).measure_pos volume hn).ne' (h.filter_mono
      (ae_mono (Measure.restrict_mono_set _ inter_subset_right)))
  exact ht'.1.not_ge (le_of_mul_le_mul_right he' hH)

end Growth

end Paper
end
