module

public import Paper.CostCoercive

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

open DeRham Bochner.Minimum Quadratic
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] [Nonempty I]
    {Q : Periods X p} {S W : Set X} {β : X → Idx I p → ℝ} {α : Smooth X p}

/-! ## A uniform estimate on the initial domain, independent of the trial -/

omit [Fintype I] [Nonempty I] in
theorem bounded_minors (p : ℕ) (C : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ M : Matrix I I ℝ, (∀ i j, ‖M i j‖ ≤ C) →
      ∀ r s : Idx I p, ‖lift p M r s‖ ≤ B := by
  let S := (univ : Set (Fin p)).pi fun _ => (univ : Set (Fin p)).pi fun _ =>
    closedBall (0:ℝ) C
  have hs : IsCompact S := isCompact_univ_pi fun _ =>
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hc : Continuous fun A : Fin p → Fin p → ℝ => (Matrix.of A).det :=
    (continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)).matrix_det
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|B|+1,by positivity,fun M hM r s => ?_⟩
  apply le_trans _ ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))
  exact hB (fun i j => M (pick r i) (pick s j)) (fun _ _ _ _ =>
    mem_closedBall_zero_iff.mpr (hM _ _))

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [Nonempty I] [FiniteDimensional ℝ X] in
theorem block_bound (R : NormalChart X Y I) (hk : Window K) (ha : Padded K a) (hs : IsCompact S) (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ S, ∀ i : Idx I p, lift p (R.block (rate K) x) i i ≤ C := by
  obtain ⟨C,hC⟩ := hess_bound hk ha
  have hc : Continuous (fun x : X => R.tangentMap x) :=
    continuous_pi fun i => (R.smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn hc.continuousOn
  have hu (x : X) (hx : x ∈ S) (i : I) : ‖R.tangentMap x i‖ ≤ |B| :=
    (norm_le_pi_norm _ _).trans ((hB x hx).trans (le_abs_self _))
  have hh (x : X) (hx : x ∈ S) (i j : I) : ‖R.block (rate K) x i j‖ ≤ |C| * |B| * |B| := by
    let F := hess (rate K) (R.u x)
    have he : ‖F‖ ≤ |C| := (hC _ (R.unit x)).trans (le_abs_self _)
    have hf := (F.le_opNorm (R.tangentMap x j)).trans
      (mul_le_mul he (hu x hx j) (norm_nonneg _) (abs_nonneg _))
    exact ((F (R.tangentMap x j)).le_opNorm (R.tangentMap x i)).trans
      (mul_le_mul hf (hu x hx i) (norm_nonneg _) (by positivity))
  obtain ⟨M,hM,he⟩ := bounded_minors (I:=I) p (|C| * |B| * |B|)
  exact ⟨M,hM,fun x hx i => (le_abs_self _).trans (he _ (hh x hx) i i)⟩

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [Nonempty I] in
theorem Initial.floor (h : R.Initial N K L) (p : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ closure (R.contactDomain K L),
      c ≤ R.multiplier K L p x := by
  obtain ⟨a,ha⟩ := h.left
  have he := R.multiplier_cont h.first h.second ha p
  obtain ⟨C,hC⟩ := h.compact.exists_bound_of_continuousOn
    (he.continuousOn.inv₀ (fun x hx => (h.positive p hx).ne'))
  refine ⟨(|C|+1)⁻¹,by positivity,fun x hx => ?_⟩
  have hh := hC x hx
  rw [Pi.inv_apply,Real.norm_of_nonneg (inv_pos.mpr (h.positive p hx)).le] at hh
  have hn := inv_anti₀ (inv_pos.mpr (h.positive p hx))
    (hh.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))
  rwa [inv_inv] at hn

end NormalChart
end Paper
end
