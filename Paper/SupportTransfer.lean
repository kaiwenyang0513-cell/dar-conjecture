module

public import Paper.RightHessian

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

variable {V : Set X} {T : Set (Rn B.k)} {z : Rn B.k} {y : Rn B.m}

namespace Series
variable {B} (S : B.Series)
open Cells FaceGrowth

/-! ## Transfer of almost-everywhere statements along the support graph -/

include S in
theorem transfer (p : Param B.k) {P : Rn B.m → Prop}
    (hg : ∀ᵐ y ∂volume.restrict (B.chart.pull (B.sliceAt p) (B.innerLabels p)), P y) :
    ∀ᵐ u ∂B.normalMeasure, u ∈ B.active p → P (B.horizontal p (B.split.slope u)) := by
  rcases (B.active p).eq_empty_or_nonempty with he|he
  · simp [he]
  have hd := B.regular (he.mono (B.active_valid p))
  rw [← B.chart.inverse_map hd (B.inner_measurable p) (B.horizontal_measurable p)
    (fun w hw => B.lift_proj (B.inner_subset p hw))] at hg
  have he := ae_of_ae_map (B.horizontal_measurable p).aemeasurable hg
  have hm : Measurable (S.weight p) :=
    (S.mass_meas measurable_id measurable_const).ennreal_ofReal
  rw [S.inner_weight p,ae_withDensity_iff hm] at he
  have hs : ∀ᵐ w ∂B.ref, w ∈ B.innerLabels p → P (B.horizontal p w) := by
    rw [← ae_restrict_iff' (B.inner_measurable p)]
    filter_upwards [he,S.positive p] with w hw hp using hw (ENNReal.ofReal_pos.mpr hp).ne'
  rw [← B.map_raw] at hs
  apply B.from_raw.ae_le
  filter_upwards [ae_of_ae_map B.split.measurable_slope.aemeasurable hs] with u hu
  exact fun hm => hu ⟨_,hm,rfl⟩

theorem hessian_ae (p : Param B.k) :
    ∀ᵐ u ∂B.normalMeasure, u ∈ B.active p →
      (S.atNormal u).hessian p = B.actual p (B.split.slope u) := by
  have hs : ∀ᵐ w ∂B.ref, w ∈ B.innerLabels p →
      (S.family w).hessian p = B.actual p w := by
    rw [← ae_restrict_iff' (B.inner_measurable p)]
    filter_upwards [S.equality p 1,S.positive p] with w hw hp
    exact (S.family w).recover hp hw
  rw [← B.map_raw] at hs
  apply B.from_raw.ae_le
  filter_upwards [ae_of_ae_map B.split.measurable_slope.aemeasurable hs] with u hu
  exact fun hm => hu ⟨_,hm,rfl⟩

end Series

end Band

end Coordinate

end Sections
end Paper
end
