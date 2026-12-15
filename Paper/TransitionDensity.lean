module

public import Paper.TransitionMetric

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

open Equality Compound
variable {R}
namespace Cover
variable (h : R.Cover N K L t)
include h

/-! ## Exact equality of the two energy densities under the Gauss map -/

omit [FiniteDimensional ℝ X] in
theorem inverse_energy (hx : x ∈ R.contactDomain (blend K L t) L) (he : R.e = N.e)
    (v : Idx I p → ℝ) :
    ENNReal.ofReal ((gap K L (R.normal (blend K L t) x))^p) *
      cost (lift p (R.second (blend K L t) x))
        (pullVector R.e.toBasis N.e.toBasis (fderiv ℝ (R.transfer N (blend K L t)) x) v) =
      ENNReal.ofReal (Compound.energy
        ((N.chart K L).R (t,R.transfer N (blend K L t) x))⁻¹ v) := by
  have hu := h.gap_pos (interior_subset (show R.ray _ _ ∈ interior L from hx))
  have ht := h.transition_unit hx he
  rw [← cost_power hu,h.metric_pull hx,← cost_lift (h.positive hx)]
  simpa only [Compound.transpose] using! cost_coordinate (unit_right ht)
    ((N.chart K L).R (t,R.transfer N (blend K L t) x)) v

theorem pull_density (hx : x ∈ R.contactDomain (blend K L t) L) (he : R.e = N.e)
    (hb : R.b = N.b) (α : DeRham.Smooth X p) :
    R.radialDensity K L (blend K L t)
      (pullField R.e.toBasis N.e.toBasis (R.transfer N (blend K L t))
        (fun z => Bochner.coefficients N.e.toBasis p (α.val z))) x =
    ENNReal.ofReal |(fderiv ℝ (R.transfer N (blend K L t)) x).det| *
      ENNReal.ofReal (N.energyDensity K L t α (R.transfer N (blend K L t) x)) := by
  have hu := h.gap_pos (interior_subset (show R.ray _ _ ∈ interior L from hx))
  have ha := h.change_area hx he hb
  rw [radialDensity,pow_succ,mul_assoc,mul_comm (_ ^ p),← ha]
  rw [ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (show 0 ≤ N.mass K L (t,R.transfer N (blend K L t) x) from abs_nonneg _)),mul_assoc,pullField,
    h.inverse_energy hx he,ENNReal.ofReal_mul (abs_nonneg _),mul_assoc,
    ← ENNReal.ofReal_mul (show 0 ≤ N.mass K L (t,R.transfer N (blend K L t) x)
      from abs_nonneg _)]
  rfl

end Cover

end NormalChart
end Paper
end
