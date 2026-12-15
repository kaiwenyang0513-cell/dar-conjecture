module

public import Paper.ResidualEstimate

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

open Bochner Bochner.Field Bochner.Minimum Quadratic
variable {S U : Set Y} {φ : Y → ℝ} {w : Total J} {γ : ℕ → Y → Idx J p → ℝ}

open Blur
variable {n : ℕ} {δ : ℝ} {b₀ : Idx J p → ℝ}

/-! ## The differential bound on the mollified form -/

omit [Nontrivial Y] in
theorem Closed.derivative_bound (hc : Closed e U β) (hb : MemLp β 2 volume)
    (hi : closedBall x (Blur.radius n) ⊆ U)
    (hh : ∀ i, ‖part (e i) (mix volume n (insertField e v β)) x‖ ≤ M) :
    ‖part v (mix volume n β) x‖ ≤ (∑ i : J, ‖eps i‖)*M := by
  let z := part v (mix volume n β) x
  have he : ‖z‖ ≤ ‖embed p z‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    exact (congrArg norm (congrFun (project_embed z) i)).symm.le.trans
      (norm_le_pi_norm (embed p z) i.val)
  apply he.trans
  unfold z
  rw [hc.cartan e hb hi,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact ((eps i).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hh i) (norm_nonneg _))

variable {e}

theorem Solution.moll (h : Solution e K L T β) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (n : ℕ) (v x : Y), closedBall x (Blur.radius n) ⊆ region K L T →
      ∀ b : Idx J p → ℝ,
        ‖part v (mix volume (fine n) (residual e K L T β b)) x‖ ≤ D / Blur.radius n *
          Real.sqrt (mix volume n (bending K L T v) x) *
          Real.sqrt (mix volume n (errorEnergy e K L T β b) x) := by
  obtain ⟨_,_,_,hc⟩ := h.controls
  obtain ⟨D,hD,hd⟩ := h.contraction
  obtain ⟨F,hF,hf⟩ := gradient_estimate (Y:=Total J) (volume : Measure Y)
  let m := ∑ i : J, ‖eps i‖
  have hm : 0 ≤ m := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨m*(F*D),by positivity,fun n v x hx b => ?_⟩
  have hi : closedBall x (Blur.radius (fine n)) ⊆ region K L T :=
    by rw [Blur.half]; exact (closedBall_subset_closedBall (half_le_self (Blur.positive n).le)).trans hx
  have h₀ (i : J) := hf n (e i) (e.norm_eq_one _) x _ hx D hD.le _ _ _
    (hc.bending_mem v) (h.error_mem b) (hc.bending_nonneg v) (Eventually.of_forall (error_nonneg e K L T β b))
    (insert_mem e (h.residual_mem b) v) (hd b v)
  refine ((h.residual_closed b).derivative_bound e (h.residual_mem b) hi h₀).trans_eq ?_
  unfold m
  ring

end Sweep
end Paper
end
