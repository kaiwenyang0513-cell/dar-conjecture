module

public import Paper.ContinuousCosts

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Compound

variable {I J K : Type*}
    [Fintype I] [Fintype J] [Fintype K] {p : ℕ}

open scoped MatrixOrder

open MeasureTheory
open scoped ENNReal
variable {A B : Matrix I I ℝ} {H : Matrix I J ℝ} {R : Matrix J I ℝ} {v w : I → ℝ}
    {c : ℝ} {C : ℝ≥0∞}

variable {X : Type*} [LinearOrder I] [LinearOrder J] {S : Set X} {M : X → Matrix I I ℝ} {k : X → ℝ}

/-! ## Uniform domination on compact families of positive definite matrices -/

open Metric

theorem compact_cost [TopologicalSpace X] (hs : IsCompact S) (hk : Continuous k)
    (hm : Continuous M) (hp : ∀ x ∈ S, (M x).PosDef) (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ S, ∀ v : Idx I p → ℝ,
      ENNReal.ofReal (k x) * cost (lift p (M x)) v ≤ ENNReal.ofReal (C * ‖v‖^2) := by
  let F (z : X × (Idx I p → ℝ)) := max (k z.1) 0 * energy (M z.1)⁻¹ z.2
  have hc : ContinuousOn F (S ×ˢ sphere 0 1) := by
    intro z hz
    have ht := (charge_cont (hp _ hz.1) z.2).comp
      (f:=fun w : X × (Idx I p → ℝ) => (M w.1,w.2))
      ((hm.comp continuous_fst).prodMk continuous_snd).continuousAt
    exact ((((hk.comp continuous_fst).max continuous_const).continuousAt.mul ht)).continuousWithinAt
  obtain ⟨C,hC⟩ := (hs.prod (isCompact_sphere _ _)).exists_bound_of_continuousOn hc
  refine ⟨|C|+1,by positivity,fun x hx v => ?_⟩
  have hkx : ENNReal.ofReal (k x) = ENNReal.ofReal (max (k x) 0) := by
    rcases le_total 0 (k x) with h|h
    · rw [max_eq_left h]
    rw [max_eq_right h,ENNReal.ofReal_of_nonpos h,ENNReal.ofReal_zero]
  rw [cost_lift (hp x hx),hkx,
    ← ENNReal.ofReal_mul (le_max_right _ _)]
  apply ENNReal.ofReal_le_ofReal
  by_cases hv : v = 0
  · simp [hv,energy,eval]
  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := norm_smul_inv_norm (𝕜:=ℝ) hv
  have he : ‖v‖ • w = v := smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) _
  have h : F (x,w) ≤ |C|+1 := by
    have ht := hC (x,w) ⟨hx,mem_sphere_zero_iff_norm.mpr hw⟩
    exact (le_abs_self _).trans (ht.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))
  have hl := mul_le_mul_of_nonneg_right h (sq_nonneg ‖v‖)
  exact le_trans (le_of_eq (by
    change _ = max (k x) 0 * energy (M x)⁻¹ w * ‖v‖^2
    have he' := quadratic_scale w (M x)⁻¹ ‖v‖
    rw [he] at he'
    rw [he']; ring)) hl

variable [MeasurableSpace X] {μ : Measure X} {f : X → Idx I p → ℝ}

omit [LinearOrder I] in
theorem finite_square (hf : MemLp f 2 μ) (hc : 0 ≤ c) :
    (∫⁻ x, ENNReal.ofReal (c * ‖f x‖^2) ∂μ) ≠ ∞ := by
  have hi : Integrable (fun x => ‖f x‖^2) μ :=
    MemLp.integrable_norm_pow (p:=2) (by simpa using hf) (by decide)
  exact ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x =>
    mul_nonneg hc (sq_nonneg ‖f x‖))).mp (hi.const_mul c).hasFiniteIntegral).ne

end Compound
end Paper
end
