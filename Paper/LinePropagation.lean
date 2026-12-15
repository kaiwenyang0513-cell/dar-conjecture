module

public import Paper.LineInequality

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

/-! ## Constancy of the form along an extendible segment -/

theorem vanish (b : Idx J p → ℝ) (hb : residual e K L T β b x = 0) :
    residual e K L T β b (along x v 1) = 0 := by
  obtain ⟨D,hD,h₁⟩ := h.differences
  obtain ⟨C,hC,h₂⟩ := h.inverse_bound
  have ht : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hz : (∫ s in Ioc (0:ℝ) 1, errorEnergy e K L T β b (along x v s)) = 0 := by
    refine gronwall_zero (h.averages ht b).1 (fun _ => error_nonneg _ _ _ _ _ _ _)
      (mul_nonneg hC.le hD) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,h.valid ht] with s hs hw
    have he := Ioc_subset_Icc_self hs
    have hh := h₁ s he hw b
    rw [hb,sub_zero] at hh
    rw [mul_assoc]
    exact (h₂ s he hw b).trans (mul_le_mul_of_nonneg_left hh hC.le)
  have hh := h₁ 1 ht h.right b
  rw [hb,sub_zero,hz,mul_zero] at hh
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hh.antisymm (sq_nonneg _)))

theorem propagate {b : Idx J p → ℝ} (hb : tensor e K L p x *ᵥ b = β x) :
    tensor e K L p (along x v 1) *ᵥ b = β (along x v 1) := by
  have hx : residual e K L T β b x = 0 := by
    rw [residual,Pi.sub_apply,constant_at e b h.line.start,hb,sub_self]
  have hh := h.vanish b hx
  rw [residual,Pi.sub_apply,constant_at e b (h.line.here (right_mem_Icc.mpr zero_le_one))] at hh
  exact (sub_eq_zero.mp hh).symm

end Sample

end Sweep
end Paper
end
