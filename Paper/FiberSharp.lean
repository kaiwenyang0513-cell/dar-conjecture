module

public import Paper.MeasurableInverse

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

variable {k : ℕ → ℕ} {W : Y → ℝ≥0∞}

/-! ## The distinguished representative is unchanged along the line -/

def sharp (K L : Set Y) (β : Y → Idx J p → ℝ) (x : Y) :=
  leastSolve (tensor e K L p x) (β x)

theorem sharp_meas (K L : Set Y) (hm : Measurable β) : Measurable (sharp e K L β) :=
  solve_meas (tensor_meas e K L) hm

variable {e}
theorem Estimates.sharp_at (H : Estimates e K L T β k W) (hx : x ∈ region K L T)
    (hw : W x ≠ ⊤) :
    Least (tensor e K L p x) (β x) (sharp e K L β x) := by
  obtain ⟨_,_,_,hc⟩ := H.solution.controls
  have hr := H.regular x hx hw
  exact least_correct (lift_psd _ (hc.positive e hx hr.1)) hr.2

theorem Sample.sharp_eq (h : Sample e K L T β k W x v δ) :
    sharp e K L β x = sharp e K L β (along x v 1) := by
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h₁ : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hs := h.estimates.sharp_at h.line.start h.left
  have ht := h.estimates.sharp_at (h.line.here h₁) h.right
  have he := h.propagate hs.1
  apply hs.unique ht he
  obtain ⟨_,_,_,hc⟩ := h.estimates.solution.controls
  have hr := (h.estimates.regular x h.line.start h.left).1
  have hp : (tensor e K L p x).PosSemidef := lift_psd _ (hc.positive e h.line.start hr)
  have hi := h.line.tensor_order e hc p h₀ h₁ (by simpa [along] using hr)
    (h.estimates.regular _ (h.line.here h₁) h.right).1
  rw [show along x v 0 = x by simp [along]] at hi
  rw [← hs.1,← sub_eq_zero,← mulVec_sub,← hp.dotProduct_mulVec_zero_iff,star_trivial]
  refine le_antisymm ((eval_mono hi _).trans_eq ?_) (eval_nonneg hp _)
  rw [Compound.eval,Matrix.smul_mulVec,Matrix.mulVec_sub,ht.1,he,sub_self,smul_zero,dotProduct_zero]

end Sweep
end Paper
end
