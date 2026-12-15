module

public import Paper.SpatialRestriction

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

open Equality Compound Sweep
variable {T M : ℝ}

open Sections.Coordinate
variable {J : Type*} [LinearOrder J] [Fintype J] (d : OrthonormalBasis J ℝ Y)
    {β α : Y → Idx J p → ℝ}

namespace Track
variable {R} (h : R.Track K L T)
include h

/-! ## Restriction of the inverse quadratic cost to a spatial slice -/

omit [FiniteDimensional ℝ X] in
theorem spatial_metric (hz : z ∈ R.radialSlab K L T)
    (hd : DifferentiableAt ℝ (Sweep.gradient K L) (R.path K L z)) :
    (R.radialMatrix d (blend K L z.1) z.2)ᵀ *
      Coef.mat d (fderiv ℝ (Sweep.gradient K L) (R.path K L z)) *
      R.radialMatrix d (blend K L z.1) z.2 =
    (gap K L (R.normal (blend K L z.1) z.2))⁻¹ • R.second (blend K L z.1) z.2 := by
  have hg := h.toTube.gap_pos (h.into hz)
  rw [h.normal_path hz] at hg
  rw [Matrix.mul_assoc,radialMatrix]
  rw [show Coef.mat d = coord d.toBasis d.toBasis by rfl,← coord_comp]
  ext i j
  rw [inner_matrix,Matrix.smul_apply,smul_eq_mul,second,Matrix.of_apply,
    h.restrict_pairing hz hd,inv_mul_cancel_left₀ hg.ne']
  rfl

omit [FiniteDimensional ℝ X] in
theorem spatial_cost (hz : z ∈ R.radialSlab K L T)
    (hd : DifferentiableAt ℝ (Sweep.gradient K L) (R.path K L z)) (β : Y → Idx J p → ℝ) :
    ENNReal.ofReal ((gap K L (R.normal (blend K L z.1) z.2))^p) *
      cost (lift p (R.second (blend K L z.1) z.2)) (R.spatialPull d (blend K L z.1) β z.2) ≤
      expense d K L β (R.path K L z) := by
  have hg := h.toTube.gap_pos (h.into hz)
  rw [h.normal_path hz] at hg
  rw [← cost_power hg,← h.spatial_metric d hz hd,Compound.mul,Compound.mul,Compound.transpose]
  exact cost_pull _ _ _

theorem spatial_density (hz : z ∈ R.radialSlab K L T)
    (hd : DifferentiableAt ℝ (Sweep.gradient K L) (R.path K L z)) (β : Y → Idx J p → ℝ) :
    R.radialDensity K L (blend K L z.1) (R.spatialPull d (blend K L z.1) β) z.2 ≤
      ENNReal.ofReal (gap K L (R.normal (blend K L z.1) z.2) * R.area (blend K L z.1) z.2) *
        expense d K L β (R.path K L z) := by
  have hg := h.toTube.gap_pos (h.into hz)
  rw [h.normal_path hz] at hg
  apply le_trans _ (mul_le_mul_right (h.spatial_cost d hz hd β) _)
  rw [radialDensity,pow_succ,← mul_assoc,← ENNReal.ofReal_mul
    (mul_pos hg (R.area_pos (h.toTube.window (h.in_interval hz)) z.2)).le]
  apply le_of_eq
  congr 2
  ring

end Track

end NormalChart
end Paper
end
