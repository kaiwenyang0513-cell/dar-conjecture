module

public import Paper.NormalTruncation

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

/-! ## Large-value tails of the radial pullback against a fixed test -/

variable {J : Type*} [Fintype J] {v : Y → J → ℝ} {B ε : ℝ} [IsFiniteMeasure σ]

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [BorelSpace Y]

theorem tail_pair (hg : MemLp g 2 μ) (hv : Measurable v)
    (B C : ℝ) (hε : 0 < ε) :
    ∃ m, ∀ e : X → Y, DominatedMap μ σ C e → ∀ f : X → I → ℝ, MemLp f 2 μ → size μ f ≤ B →
      dist (∫ x, f x ⬝ᵥ g x ∂μ) (∫ x in (e ⁻¹' tailSet v m)ᶜ, f x ⬝ᵥ g x ∂μ) < ε := by
  obtain ⟨m,hm⟩ := tail_test (σ:=σ) hg hv ((Fintype.card I:ℝ) * Real.sqrt B) C hε
  refine ⟨m,fun e he f hf hb => ?_⟩
  let S := e ⁻¹' tailSet v m
  have hs : MeasurableSet S := (tail_meas hv m).preimage he.measurable
  have ht : size (μ.restrict S) f ≤ B :=
    (setIntegral_le_integral (integrable hf) (Eventually.of_forall fun _ => sq_nonneg _)).trans hb
  rw [dist_eq_norm,← integral_add_compl hs (dot_mem hf hg),add_sub_cancel_right]
  exact (dot_size (hf.restrict S) (hg.restrict S)).trans_lt
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht)
      (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)).trans_lt (hm e he))

theorem uncut (hg : MemLp g 2 μ) (hv : Measurable v)
    (he : DominatedMap μ σ C e) (hF : ∀ᶠ i in atTop, DominatedMap μ σ C (F i))
    (hf : MemLp f 2 μ) (ha : ∀ᶠ i in atTop, MemLp (a i) 2 μ ∧ size μ (a i) ≤ B)
    (ht : ∀ m, Tendsto (fun i => ∫ x in (F i ⁻¹' tailSet v m)ᶜ, a i x ⬝ᵥ g x ∂μ)
      atTop (𝓝 (∫ x in (e ⁻¹' tailSet v m)ᶜ, f x ⬝ᵥ g x ∂μ))) :
    Tendsto (fun i => ∫ x, a i x ⬝ᵥ g x ∂μ) atTop (𝓝 (∫ x, f x ⬝ᵥ g x ∂μ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε' : 0 < ε/3 := by positivity
  obtain ⟨m,hm⟩ := tail_pair (σ:=σ) hg hv (max B (size μ f)) C hε'
  have hw := hm e he f hf (le_max_right _ _)
  filter_upwards [hF,ha,Metric.tendsto_nhds.mp (ht m) (ε/3) hε'] with i hi ha' ht'
  have hx := hm _ hi (a i) ha'.1 (ha'.2.trans (le_max_left _ _))
  rw [dist_comm] at hw
  exact (dist_triangle4 _ _ _ _).trans_lt ((add_lt_add (add_lt_add hx ht') hw).trans_eq (by ring))

end Quadratic
end Paper
end
