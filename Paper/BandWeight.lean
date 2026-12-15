module

public import Paper.BandTests
public import Paper.BandMeasurability
public import Paper.LabelInverse
public import Paper.MongeDensity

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

/-! ## The zeroth identity on the closed face, positivity in the interior -/

namespace Series
variable {B} (S : B.Series)

def weight (p : Param B.k) (w : Rn B.m) := ENNReal.ofReal ((S.family w).mass p)

theorem closed_weight (p : Param B.k) :
    (B.chart.measure (B.sliceAt p)).restrict (B.closedLabels p) =
      (B.ref.restrict (B.closedLabels p)).withDensity (S.weight p) := by
  rcases (B.valid p).eq_empty_or_nonempty with h|h
  · simp [closedLabels,h]
  exact B.chart.change_weight B.frame (B.regular h) (B.valid_labels p)
    (S.signed (Nat.zero_le _) h) (Family.nilSlot _)

theorem inner_weight (p : Param B.k) :
    (B.chart.measure (B.sliceAt p)).restrict (B.innerLabels p) =
      (B.ref.restrict (B.innerLabels p)).withDensity (S.weight p) := by
  have hw := congrArg (fun μ : Measure (Rn B.m) => μ.restrict (B.innerLabels p))
    (S.closed_weight p)
  rwa [restrict_withDensity (B.inner_measurable p),
    Measure.restrict_restrict_of_subset (B.inner_subset p),
    Measure.restrict_restrict_of_subset (B.inner_subset p)] at hw

theorem positive (p : Param B.k) :
    ∀ᵐ w ∂B.ref.restrict (B.innerLabels p), 0 < (S.family w).mass p := by
  rw [ae_restrict_iff' (B.inner_measurable p)]
  filter_upwards [S.tests] with w hw
  rintro ⟨u,hu,rfl⟩
  exact (hw u hu.1 rfl).positive hu.2

include S in
theorem twice (p : Param B.k) :
    ∀ᵐ w ∂B.ref.restrict (B.innerLabels p),
      DifferentiableAt ℝ (B.chart.grad (B.sliceAt p)) (B.horizontal p w) := by
  rcases (B.valid p).eq_empty_or_nonempty with hv|hv
  · have he : B.innerLabels p = ∅ := eq_empty_of_subset_empty
      ((B.inner_subset p).trans (by simp [closedLabels,hv]))
    simp [he]
  exact B.chart.on_support (B.regular hv) (B.inner_measurable p) (B.horizontal_measurable p)
    (fun _ hw => B.lift_proj (B.inner_subset p hw))
    (S.mass_meas measurable_id measurable_const) (S.inner_weight p) (S.positive p)

end Series

end Band

end Coordinate

end Sections
end Paper
end
