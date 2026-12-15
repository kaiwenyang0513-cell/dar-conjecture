module

public import Paper.IntegralGronwall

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

variable {e} {k : ℕ → ℕ} {W : Y → ℝ≥0∞}

namespace Sample
variable (h : Sample e K L T β k W x v δ)
include h

/-! ## Passing to the limit and using the fixed image of the compound Hessian -/

theorem differences :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc (0:ℝ) 1, W (along x v t) ≠ ⊤ →
      ∀ b : Idx J p → ℝ,
      ‖residual e K L T β b (along x v t)-residual e K L T β b x‖^2 ≤
        D * ∫ s in Ioc (0:ℝ) t, errorEnergy e K L T β b (along x v s) := by
  obtain ⟨D,hD,h₁⟩ := h.line.smoothed h.estimates.solution
  refine ⟨D,hD,fun t ht hw b => ?_⟩
  have he := h.estimates.endpoint (h.line.here ht) hw b
  have hh := h.estimates.endpoint h.line.start h.left b
  exact le_of_tendsto_of_tendsto ((he.sub hh).norm.pow 2) ((h.averages ht b).2.const_mul D)
    ((h.estimates.growing.tendsto_atTop.eventually h₁).mono fun _ hi => hi _ ht b)

theorem inverse_bound :
    ∃ D : ℝ, 0 < D ∧ ∀ t ∈ Icc (0:ℝ) 1, W (along x v t) ≠ ⊤ →
      ∀ b : Idx J p → ℝ,
      errorEnergy e K L T β b (along x v t) ≤
        D*‖residual e K L T β b (along x v t)‖^2 := by
  obtain ⟨_,_,_,hc⟩ := h.estimates.solution.controls
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hw : W (along x v 0) ≠ ⊤ := by simpa [along] using h.left
  have hr := h.estimates.regular _ (h.line.here h₀) hw
  have hp : (tensor e K L p (along x v 0)).PosSemidef :=
    lift_psd _ (hc.positive e (h.line.here h₀) hr.1)
  have hδ := h.line.pos
  obtain ⟨D,hD,hd⟩ := relative_cost hp (show 0 < ((δ/(1+δ))⁻¹)^p by positivity)
  refine ⟨D,hD,fun t ht ht' b => ?_⟩
  have hu := h.line.here ht
  have hv := h.estimates.regular _ hu ht'
  rw [errorEnergy,value,indicator_of_mem hu]
  exact hd _ (h.line.tensor_order e hc p h₀ ht hr.1 hv.1)
    (h.line.tensor_order e hc p ht h₀ hv.1 hr.1) _ (h.estimates.solution.shifted hu hv b).1

end Sample

end Sweep
end Paper
end
