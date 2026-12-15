module

public import Paper.JointUpper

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

open Equality Sections.Windows
namespace Sweep
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {K L D : Set Y} {a b c d s t r T M : ℝ} {u v w x y z : Y}
    {P Z : ℕ → Set Y} {q : ℕ → Y} {τ : ℕ → ℝ}

open Compound
variable [Nontrivial Y] {J : Type*} [LinearOrder J] [Fintype J] (e : OrthonormalBasis J ℝ Y)
    {p : ℕ} {β : Y → Idx J p → ℝ}

variable [MeasurableSpace Y] [BorelSpace Y] {f : ℝ → ℝ≥0∞}

/-! ## Uniform ellipticity is only needed from above -/

open Quadratic

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem tensor_bound (p : ℕ) (T a c M : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ K L : Set Y, Control K L T a c M →
      ∀ y ∈ region K L T, ∀ i j : Idx J p, ‖tensor e K L p y i j‖ ≤ B := by
  obtain ⟨B,hB,hb⟩ := NormalChart.bounded_minors (I:=J) p (Control.constantGrad T a c M)
  refine ⟨B,hB,fun K L h y hy => hb _ ?_⟩
  intro i j
  rw [Coef.entry]
  apply (norm_inner_le_norm _ _).trans
  rw [e.norm_eq_one,one_mul]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [e.norm_eq_one,mul_one]
  exact h.norm_bound hy

theorem coercive (p : ℕ) (T a c M : ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∀ K L : Set Y, Control K L T a c M →
      ∀ β : Y → Idx J p → ℝ, Measurable β → (∀ y ∉ region K L T, β y = 0) →
      ∀ C : ℝ≥0∞, C ≠ ⊤ → (∫⁻ y in region K L T, expense e K L β y) ≤ C →
      MemLp β 2 volume ∧ size volume β ≤ b*C.toReal := by
  obtain ⟨B,hB,hb⟩ := tensor_bound e p T a c M
  refine ⟨B,hB,fun K L h β hβ ho C hC hu => ?_⟩
  have he : (∫⁻ y, (region K L T).indicator (expense e K L β) y) ≤ C := by
    rw [lintegral_indicator h.toTube.opened.measurableSet]
    exact hu
  have hl (y : Y) : ENNReal.ofReal (B⁻¹*‖β y‖^2) ≤ (region K L T).indicator
      (expense e K L β) y := by
    by_cases hy : y ∈ region K L T
    · rw [indicator_of_mem hy]
      exact norm_lower hB (fun i => (le_abs_self _).trans (hb K L h y hy i i)) _
    rw [ho _ hy,norm_zero,zero_pow two_ne_zero,mul_zero,ENNReal.ofReal_zero]
    exact bot_le
  obtain ⟨hm,hi⟩ := l2_lower (inv_pos.mpr hB) (Eventually.of_forall hl) hβ.aestronglyMeasurable
    (ne_top_of_le_ne_top hC he)
  exact ⟨hm,(inv_mul_le_iff₀ hB).mp ((ENNReal.ofReal_le_iff_le_toReal hC).mp (hi.trans he))⟩

end Sweep
end Paper
end
