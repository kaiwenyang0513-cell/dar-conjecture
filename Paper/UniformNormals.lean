module

public import Paper.NormalApproximation

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

open ConvexVol.Radial Metric SupportSets CutFamily
open scoped ContDiff
open Sections Sections.SmoothBody Matrix Module
open scoped Matrix.Norms.Operator MatrixOrder
namespace NormalChart
variable {X Y I : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [LinearOrder I] [Fintype I]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] {K L D : Set Y} {i j : I} {x v : X}
    {s t r : ℝ} {z : ℝ × X} {u w : Y}
variable {N : NormalChart X Y I}

open WithLp
variable {R : NormalChart X Y I} {a b c : ℝ} {p : ℕ} {A U : Set X} {y : Y}

variable (R : NormalChart X Y I)

variable [Nontrivial Y]

open Compound RegularGauge
variable {B C η δ : ℝ} {n : ℕ}

open Equality Windows
variable {R} {P Z : ℕ → Set Y} {q : ℕ → X} {H : ℝ≥0∞}

open DeRham Bochner.Minimum
variable {S : Set X} {W M : Set Y} {ξ : Smooth Y p}

/-! ## A uniform Lipschitz bound for the radial normal maps on compact sets -/

open scoped NNReal

omit [FiniteDimensional ℝ X] in
theorem gauge_bounds (hP : Limit P K) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ i in atTop, (∀ y, c*‖y‖ ≤ rate (P i) y) ∧
      (∀ y z, |rate (P i) y-rate (P i) z| ≤ C*‖y-z‖) := by
  obtain ⟨d,hd,h⟩ := hP.inner
  obtain ⟨c,hc,h'⟩ := hP.polar.inner
  refine ⟨c,d⁻¹,hc,by positivity,?_⟩
  filter_upwards [h,h'] with i hi hj
  refine ⟨fun y => ?_,fun y z => rate_control (hP.each i) hd hi y z⟩
  by_cases hy : y = 0
  · rw [hy,rate_zero (hP.each i),norm_zero,mul_zero]
  have hb := hj (‖y‖⁻¹ • y) (norm_smul_inv_norm (𝕜:=ℝ) hy)
  change c ≤ ht (polarBody (P i)) _ at hb
  rwa [height_polar (hP.each i),rate_hom (hP.each i) (by positivity),le_inv_mul_iff₀
    (norm_pos_iff.mpr hy),mul_comm] at hb

omit [FiniteDimensional ℝ X] in
theorem ray_lipschitz (R : NormalChart X Y I) (hP : Limit P K) (hs : IsCompact S) :
    ∃ C : ℝ≥0, ∀ᶠ i in atTop, LipschitzOnWith C (R.ray (P i)) S := by
  obtain ⟨c,B,hc,hB,h⟩ := gauge_bounds hP
  obtain ⟨C,hC⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs
    ((R.smooth.of_le (by simp)).locallyLipschitz.locallyLipschitzOn)
  let k := (1 + B/c)/c
  have hk : 0 < k := by unfold k; positivity
  refine ⟨⟨k*C,by positivity⟩,?_⟩
  filter_upwards [h] with i hi
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [dist_eq_norm]
  change _ ≤ k*C * dist x y
  rw [mul_assoc]
  have hu := RegularGauge.ratio (rate (P i)) hc hi.1 hi.2 (R.ne_zero x) (R.ne_zero y)
  rw [R.unit,mul_one,← dist_eq_norm (R.u x)] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left (hC.dist_le_mul _ hx _ hy) hk.le)

omit [FiniteDimensional ℝ X] in
theorem normal_lipschitz (R : NormalChart X Y I) (hP : Limit P K)
    (ha : ∀ i, Padded (P i) a) (hs : IsCompact S) :
    ∃ C : ℝ≥0, ∀ᶠ i in atTop, LipschitzOnWith C (R.normal (P i)) S := by
  obtain ⟨C,hC⟩ := R.ray_lipschitz hP hs
  have hp := (ha 0).1
  refine ⟨⟨C/a,by positivity⟩,?_⟩
  filter_upwards [hC] with i hi
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [dist_eq_norm]
  apply (Gauge.norm_control (hP.each i) (ha i) (R.ne_zero x) (R.ne_zero y)).trans
  change _ ≤ C/a * dist x y
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hp.le
  rw [← dist_eq_norm]
  exact hi.dist_le_mul _ hx _ hy

end NormalChart
end Paper
end
