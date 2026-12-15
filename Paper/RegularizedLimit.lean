module

public import Paper.LimitNormals

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

open ConvexVol.Radial Metric SupportSets CutFamily
open scoped ContDiff
namespace Sections
open TopologicalSpace RegularGauge
namespace Windows
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {K L D : Set X} {u v x y : X} {s t r : ℝ}
variable {a b c d M C B η δ : ℝ} {z : X}

variable {A B₀ : ℕ → Set X} {w : ℕ → X} {k : ℕ → ℕ}

/-! ## Shrinking the initial domain by different gauge increments -/

open Rotations
variable [Nontrivial X] {I : Type*} [Fintype I] (e : OrthonormalBasis I ℝ X)
    {δ₀ : ℕ → ℝ}

theorem mean_error (hd : Window D) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u : X, ‖u‖ = 1 → |avg e n (rate D) u - rate D u| < ε := by
  have hp := (polar_window hd).toSolid
  obtain ⟨M,hm,hM⟩ := support_lip hp
  have ht' := (displacement_limit e).mul_const M
  rw [zero_mul] at ht'
  filter_upwards [ht'.eventually (gt_mem_nhds he)] with n hn
  intro u hu
  have hg := avg_bound e hp hm hM n u
  rw [height_polar hd,hu,mul_one] at hg
  exact hg.trans_lt hn

theorem strict_domain (hk : Window K) (hl : Window L) (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ u : X, ‖u‖ = 1 →
      rate (approx e L n (2*η)) u ≤ rate (approx e K n η) u → rate L u < rate K u := by
  filter_upwards [mean_error e hk (half_pos hη),mean_error e hl (half_pos hη)]
    with n hn hm
  intro u hu hh
  simp only [approx_rate e hk hη,approx_rate e hl (by positivity : 0 < 2*η),hu] at hh
  linarith [(abs_lt.mp (hn _ hu)).2,(abs_lt.mp (hm _ hu)).1]

theorem regularized_limit (hd : Window D) (hk : Tendsto k atTop atTop)
    (hδ : ∀ i, 0 < δ₀ i) (hz : Tendsto δ₀ atTop (𝓝 0)) :
    Limit (fun i => approx e D (k i) (δ₀ i)) D := by
  let Z (i : ℕ) := regularAverage e (polarBody D) (k i) (δ₀ i)
  have h : Limit Z (polarBody D) := by
    apply of_uniform (fun i => dual_window e hd (hδ i) _) (polar_window hd)
    intro ε he
    filter_upwards [hz.eventually (gt_mem_nhds (half_pos he)),
      hk.eventually (mean_error e hd (half_pos he))] with i hi hh
    intro u hu
    have hb := hh u hu
    simp only [(regular_rep e (polar_window hd).toSolid (k i) (hδ i)).height,height_polar hd,hu]
    rw [abs_le]
    constructor <;> linarith [abs_lt.mp hb,hδ i]
  have hp := h.polar
  rw [involution hd] at hp
  exact hp

end Windows
end Sections
end Paper
end
