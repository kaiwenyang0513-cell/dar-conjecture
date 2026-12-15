module

public import Paper.BandSlopes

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

/-! ## A single family of signed polynomials on each piece -/

abbrev Bundle (j : ℕ) := Coefficients B.ref B.labels (Fintype.card (Fin B.m)-j)
  (strictly (Fin (B.k+2))) (fun a => B.chart.sectionMatrix B.frame (B.mix a) j)

structure Series where
  nonempty : B.M.Nonempty
  block : ∀ j ≤ Fintype.card (Fin B.m), B.Bundle j

theorem series (hm : B.M.Nonempty) : Nonempty B.Series := by
  obtain ⟨u,hu⟩ := hm
  have ht : B.M.Nonempty := ⟨u,hu⟩
  exact ⟨⟨ht,fun j hj => (Upper.coefficients (H:=B.chart) (b:=B.frame) (P:=B.fixed)
    (fun i => (B.fixed_support (B.axes hu).some hu i).toRounded) (B.total_regular ht)
    (B.mixed_regular ht) B.label_set B.bounded_labels hj).some⟩⟩

namespace Series

variable {B} (S : B.Series)
omit [BorelSpace X]

def family (w : Rn B.m) : Family (Param B.k) (Fin B.m) (Fin (B.k+2)) where
  linear i := (B.base.val.coord i).toContinuousLinearMap
  coeff j r := if hj : j ≤ Fintype.card (Fin B.m) then (S.block j hj).A r w else 0

theorem coord (w : Rn B.m) (p : Param B.k) :
    (S.family w).coord p = B.coordinates p := by
  ext i
  rw [coordinates,Basis.equivFun_apply]
  rfl

theorem mat (w : Rn B.m) (p : Param B.k) (hj : j ≤ Fintype.card (Fin B.m)) :
    (S.family w).mat j p = (S.block j hj).atLabel w (B.coordinates p) := by
  simp only [Family.mat,S.coord]
  simp only [family,dite_eq_left hj,Coefficients.atLabel]

theorem signed (hj : j ≤ Fintype.card (Fin B.m)) (hv : (B.valid p).Nonempty) :
    Field B.ref (B.closedLabels p) (B.chart.sectionMatrix B.frame (B.sliceAt p) j)
      (fun w => (S.family w).mat j p) := by
  simp_rw [S.mat _ _ hj]
  apply B.chart.signed_field B.frame hj (P:=B.fixed) (B.total_regular S.nonempty)
    (B.mixed_regular S.nonempty) (S.block j hj) (B.closed_subset p)
    B.bounded_labels (B.regular hv) (B.eventually_positive p)
  filter_upwards [B.shifted_faces p] with t ht
  intro w hw
  rw [B.chart_direction]
  exact ht w hw

end Series

end Band

end Coordinate

end Sections
end Paper
end
