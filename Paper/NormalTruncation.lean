module

public import Paper.TestComposition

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

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] {σ : Measure Y} {F : ℕ → X → Y} {e : X → Y}
  {u : Y → I → ℝ}

/-! ## Cutting off large coefficients uniformly over the normal maps -/

variable {J : Type*} [Fintype J] {v : Y → J → ℝ} {m : ℕ} {B ε : ℝ}
omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [BorelSpace Y]

def tailSet (v : Y → J → ℝ) (m : ℕ) := {y | (m:ℝ) < ‖v y‖}

def cutoff (v : Y → J → ℝ) (m : ℕ) := (tailSet v m)ᶜ.indicator v

theorem tail_meas (hv : Measurable v) (m : ℕ) : MeasurableSet (tailSet v m) :=
  measurableSet_lt measurable_const hv.norm

theorem cutoff_mem [IsFiniteMeasure σ] (hv : Measurable v) (m : ℕ) :
    MemLp (cutoff v m) 2 σ := by
  apply MemLp.of_bound (hv.indicator (tail_meas hv m).compl).aestronglyMeasurable m
  filter_upwards with y
  by_cases hy : y ∈ (tailSet v m)ᶜ
  · rw [indicator_of_mem hy]; exact le_of_not_gt hy
  rw [indicator_of_notMem hy,norm_zero]
  exact Nat.cast_nonneg _

theorem tail_volume [IsFiniteMeasure σ] (hv : Measurable v) :
    Tendsto (fun m => σ (tailSet v m)) atTop (𝓝 0) := by
  have he : ⋂ m, tailSet v m = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨m,hm⟩ := exists_nat_gt ‖v y‖
    exact hm.not_ge (le_of_lt (mem_iInter.mp hy m))
  have ht := tendsto_measure_iInter_atTop (μ:=σ) (s:=tailSet v)
    (fun _ => (tail_meas hv _).nullMeasurableSet) (fun i j hij y hy =>
      (show (i:ℝ) ≤ j from Nat.cast_le.mpr hij).trans_lt (show (j:ℝ) < ‖v y‖ from hy)) ⟨0,measure_ne_top _ _⟩
  rwa [he,measure_empty] at ht

theorem tail_test [IsFiniteMeasure σ] (hg : MemLp g 2 μ) (hv : Measurable v)
    (B C : ℝ) (hε : 0 < ε) :
    ∃ m, ∀ e : X → Y, DominatedMap μ σ C e →
      B * Real.sqrt (size (μ.restrict (e ⁻¹' tailSet v m)) g) < ε := by
  by_contra! hn
  choose e he hh using hn
  have ht := ENNReal.Tendsto.const_mul (a:=ENNReal.ofReal C) (tail_volume (σ:=σ) hv)
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at ht
  have hs : Tendsto (fun m => μ (e m ⁻¹' tailSet v m)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => bot_le) ?_
    intro m
    dsimp only
    rw [← Measure.map_apply (he m).measurable (tail_meas hv m)]
    exact (he m).bound _
  have hf := ((integrable hg).tendsto_setIntegral_nhds_zero
    (s:=fun m => e m ⁻¹' tailSet v m) hs).sqrt.const_mul B
  rw [Real.sqrt_zero,mul_zero] at hf
  exact hε.not_ge (ge_of_tendsto hf (Eventually.of_forall hh))

theorem dot_size (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ x, f x ⬝ᵥ g x ∂μ‖ ≤ (Fintype.card I:ℝ) * Real.sqrt (size μ f) *
      Real.sqrt (size μ g) := by
  rw [mul_assoc]
  refine (norm_integral_le_of_norm_le ((product hf hg).const_mul (Fintype.card I:ℝ)) ?_).trans ?_
  · filter_upwards with x
    rw [dotProduct]
    refine (norm_sum_le _ _).trans ?_
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => ‖f x i*g x i‖)
      (‖f x‖*‖g x‖) (fun i _ => by
        rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm _ _) (norm_le_pi_norm _ _) (norm_nonneg _) (norm_nonneg _))
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (cauchy hf hg) (Nat.cast_nonneg _)

end Quadratic
end Paper
end
