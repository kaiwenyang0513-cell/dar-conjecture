module

public import Paper.Residual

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

namespace Solution
variable {e} (h : Solution e K L T β)
include h

/-! ## Integrability of the residual cost and its contraction estimate -/

theorem error_mem (b : Idx J p → ℝ) : Integrable (errorEnergy e K L T β b) volume := by
  have := h.tube.finite
  let D := region K L T
  have hb : MemLp (fun _ : Y => b) 2 (volume.restrict D) := memLp_const _
  have hi := (h.value_mem.integrableOn.sub ((dot_mem (h.square.restrict D) hb).const_mul 2)).add
    (dot_mem ((h.reference b).restrict D) hb)
  rw [errorEnergy,value,integrable_indicator_iff h.tube.opened.measurableSet]
  refine hi.congr ?_
  filter_upwards [h.regular,ae_restrict_mem h.tube.opened.measurableSet] with x hr hx
  have he := (h.shifted hx hr b).2
  rw [errorEnergy,value,indicator_of_mem hx] at he
  exact he.symm

theorem contraction :
    ∃ D : ℝ, 0 < D ∧ ∀ b : Idx J p → ℝ, ∀ v : Y, ∀ᵐ y ∂volume, y ∈ region K L T →
      ‖insertField e v (residual e K L T β b) y‖ ≤
        D * Real.sqrt (bending K L T v y) * Real.sqrt (errorEnergy e K L T β b y) := by
  obtain ⟨a,c,M,hc⟩ := h.controls
  obtain ⟨D,hD,hd⟩ := insertion_bound (I:=J) p (Control.constantGrad T a c M)
  refine ⟨D,hD,fun b v => ?_⟩
  filter_upwards [(ae_restrict_iff' h.tube.opened.measurableSet).mp h.regular] with y hr hy
  have hp := hc.positive e hy (hr hy).1
  have hh (i : J) : Coef.mat e (fderiv ℝ (gradient K L) y) i i ≤ Control.constantGrad T a c M := by
    rw [Coef.entry]
    apply (real_inner_le_norm _ _).trans
    rw [e.norm_eq_one,one_mul]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [e.norm_eq_one,mul_one]
    exact hc.norm_bound hy
  have he := hd _ hp hh (residual e K L T β b y) (h.shifted hy (hr hy) b).1 (e.repr v).ofLp
  rw [Coef.quadratic] at he
  rw [bending_at hy,errorEnergy,value,indicator_of_mem hy,insertField,
    show e.toBasis.equivFun v = (e.repr v).ofLp by ext;rw [Basis.equivFun_apply,e.coe_toBasis_repr_apply]]
  exact he

end Solution

end Sweep
end Paper
end
