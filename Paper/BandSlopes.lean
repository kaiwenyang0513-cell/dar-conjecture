module

public import Paper.MeasuredLift
public import Paper.SignedLocality

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {K L D : Set X} {μ : Measure X} [μ.IsAddHaarMeasure]

local notation "d" => Module.finrank ℝ X

namespace Sections
open ConvexVol.Radial Metric SupportSets CutFamily
variable {P Q R : Set X} {s γ ε η a b α β r : ℝ} {N : ℕ} [NeZero N] {U : Rotation X N}
    {u x y z : X}

namespace Coordinate
open WithLp Compound DirectionsLemma
variable {k m n : ℕ} {v : Fin k → X} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y]

open Module
variable {G : Generators K L} {C : Split X k m}

namespace Band
variable (B : Band G)

open Homogeneous
open scoped MatrixOrder
variable {p q : Param B.k} {j : ℕ} {w : Rn B.m}

/-! ## Bounded slope sets for a fixed piece of the normal partition -/

abbrev chart := Upper.standard (Rn B.m)
abbrev frame := EuclideanSpace.basisFun (Fin B.m) ℝ

def labels := B.split.slope '' B.M
def closedLabels (p : Param B.k) := B.split.slope '' B.valid p
def innerLabels (p : Param B.k) := B.split.slope '' B.active p
def ref := B.chart.reference B.fixed B.labels

theorem inner_measurable (p : Param B.k) : MeasurableSet (B.innerLabels p) :=
  (B.active_measurable p).image_of_measurable_injOn B.split.measurable_slope
    (B.injective.mono fun _ hu => hu.1)

omit [BorelSpace X]

theorem chart_direction (w : Rn B.m) : B.chart.direction w = Split.vertical w :=
  Upper.standard_join _ _

theorem closed_subset (p : Param B.k) : B.closedLabels p ⊆ B.labels :=
  image_mono fun _ h => h.1

theorem inner_subset (p : Param B.k) : B.innerLabels p ⊆ B.closedLabels p :=
  image_mono (B.active_valid p)

theorem bounded_labels : Bornology.IsBounded B.labels := by
  let f : X →L[ℝ] Rn B.m := B.split.B.proj.toContinuousLinearMap
  apply (Metric.isBounded_iff_subset_closedBall 0).mpr
  refine ⟨2*‖f‖,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  have ha := B.direction hu
  rw [mem_closedBall,dist_zero_right,Split.slope,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha)]
  apply mul_le_mul _ _ (norm_nonneg _) (by norm_num)
  · rw [inv_le_iff_one_le_mul₀ ha]
    linarith [(B.sub hu).2.1]
  · simpa only [B.unit hu,mul_one] using! f.le_opNorm u

theorem regular (hv : (B.valid p).Nonempty) : Rounded (B.sliceAt p) := by
  obtain ⟨u,hu⟩ := hv
  exact (B.at_point (B.axes hu.1).some hu).toRounded

theorem total_regular (hm : B.M.Nonempty) : Rounded B.total := by
  obtain ⟨u,hu⟩ := hm
  exact (B.total_support (B.axes hu).some hu).toRounded

theorem mixed_regular (hm : B.M.Nonempty) (a : Positive (Fin (B.k+2))) : Rounded (B.mix a.val) := by
  obtain ⟨u,hu⟩ := hm
  exact (B.mix_support (B.axes hu).some hu a.property).toRounded

theorem finite_ref (hm : B.M.Nonempty) : IsFiniteMeasure B.ref := by
  let : IsFiniteMeasure (B.chart.measure B.total) := B.chart.finite (B.total_regular hm).toSolid
  change IsFiniteMeasure ((B.chart.measure B.total).restrict B.labels)
  infer_instance

end Band

end Coordinate

end Sections
end Paper
end
