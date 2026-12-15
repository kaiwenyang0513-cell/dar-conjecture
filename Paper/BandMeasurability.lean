module

public import Paper.BandFamily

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

namespace Series
variable {B} (S : B.Series)
omit [BorelSpace X]

/-! ## Measurability in both the label and the signed parameters -/

theorem coeff_meas (j : ℕ) (e : Exponent (Fin (B.k+2)) (Fintype.card (Fin B.m)-j))
    (i l : Idx (Fin B.m) j) : Measurable fun w => (S.family w).coeff j e i l := by
  by_cases hj : j ≤ Fintype.card (Fin B.m)
  · simp only [family,dite_eq_left hj]
    exact ((S.block j hj).rep e).meas i l
  · simp only [family,dite_eq_right hj,Matrix.zero_apply]
    exact measurable_const

theorem entry_meas {Z : Type*} [MeasurableSpace Z] {p : Z → Param B.k} {w : Z → Rn B.m}
    (hw : Measurable w) (hp : Measurable p) (i l : Idx (Fin B.m) j) :
    Measurable fun z => (S.family (w z)).mat j (p z) i l := by
  simp only [Family.mat,S.coord,value,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply Finset.measurable_fun_sum
  intro e _
  have hc : Continuous (fun x => term e (B.coordinates x)) :=
    by
      exact (term_smooth (n:=1) (a:=B.coordinates)
        (fun i => (B.base.val.coord i).toContinuousLinearMap.contDiff) e).continuous
  exact (hc.measurable.comp hp).mul ((S.coeff_meas j e i l).comp hw)

theorem mass_meas {Z : Type*} [MeasurableSpace Z] {p : Z → Param B.k} {w : Z → Rn B.m}
    (hw : Measurable w) (hp : Measurable p) :
    Measurable fun z => (S.family (w z)).mass (p z) :=
  S.entry_meas hw hp (Family.nilSlot _) _

end Series

end Band

end Coordinate

end Sections
end Paper
end
