module

public import Paper.BandWeight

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

/-! ## The identities for all exterior powers at an interior section -/

def actual (p : Param B.k) (w : Rn B.m) :=
  Coef.mat B.frame (B.chart.hess (B.sliceAt p) (B.horizontal p w))

namespace Series
variable {B} (S : B.Series)

theorem equality (p : Param B.k) (j : ℕ) :
    ∀ᵐ w ∂B.ref.restrict (B.innerLabels p), (S.family w).mat j p =
      (S.family w).mass p • Compound.lift j (B.actual p w) := by
  rcases (B.valid p).eq_empty_or_nonempty with hv|hv
  · have he : B.innerLabels p = ∅ := eq_empty_of_subset_empty
      ((B.inner_subset p).trans (by simp [closedLabels,hv]))
    simp [he]
  by_cases hj : j ≤ Fintype.card (Fin B.m)
  · have hf := (S.signed hj hv).restrict (B.inner_subset p)
      (G:=B.chart.sectionMatrix B.frame (B.sliceAt p) j) (fun _ _ _ => rfl)
    have he := B.chart.identify_entry B.frame (B.regular hv) (B.inner_measurable p)
      (B.bounded_labels.subset ((B.inner_subset p).trans (B.closed_subset p)))
      (B.horizontal_measurable p) (fun _ hw => B.lift_proj (B.inner_subset p hw))
      (S.mass_meas measurable_id measurable_const) (S.inner_weight p) (S.positive p) hf
    filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (he i)] with w hw
    exact Matrix.ext fun i l => hw i l
  exact Eventually.of_forall fun w => Matrix.ext fun i _ =>
    (hj (by simpa only [Fintype.card_fin] using subset_card i)).elim

end Series

end Band

end Coordinate

end Sections
end Paper
end
