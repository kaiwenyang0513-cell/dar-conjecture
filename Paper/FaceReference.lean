module

public import Paper.RowsIntegral
public import Paper.RemoveCosine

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

/-! ## The common reference measure in normal coordinates

The Jacobian factor is the reciprocal vertical component of a unit
normal. It is placed in the reference measure for all three laws. -/

def normalMeasure := B.raw.withDensity (fun u => (B.full.cos u)⁻¹)

omit [BorelSpace X] in
theorem jac (hu : u ∈ B.M) : (B.full.cos u)⁻¹ = ENNReal.ofReal ⟪u,B.split.e⟫⁻¹ := by
  have hh := B.direction hu
  change (ENNReal.ofReal (max 0 ⟪u,B.split.e⟫))⁻¹ = _
  rw [max_eq_right hh.le,ENNReal.ofReal_inv_of_pos hh]

omit [BorelSpace X] in
theorem finite_raw (hm : B.M.Nonempty) : IsFiniteMeasure B.raw := by
  let : IsFiniteMeasure B.ref := B.finite_ref hm
  unfold raw
  infer_instance

theorem finite_normal (hm : B.M.Nonempty) : IsFiniteMeasure B.normalMeasure := by
  let : IsFiniteMeasure B.raw := B.finite_raw hm
  apply isFiniteMeasure_withDensity
  apply ne_of_lt
  refine lt_of_le_of_lt (b:=∫⁻ _ : X, ENNReal.ofReal 2 ∂B.raw) (lintegral_mono_ae ?_) ?_
  · filter_upwards [B.in_piece] with u hu
    rw [B.jac hu]
    apply ENNReal.ofReal_le_ofReal
    rw [inv_le_iff_one_le_mul₀ (B.direction hu)]
    linarith [(B.sub hu).2.1]
  rw [lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

omit [BorelSpace X] in
theorem from_raw : B.normalMeasure ≪ B.raw := withDensity_absolutelyContinuous _ _

namespace Series
variable {B} (S : B.Series)

theorem good :
    ∀ᵐ u ∂B.normalMeasure, Nonempty (G.Axes u B.split.project) ∧
      FaceGrowth.Data (G.region u B.split.project) (S.atNormal u).mass (S.atNormal u).hessian := by
  have ht := S.data
  rw [← B.map_raw] at ht
  apply B.from_raw.ae_le
  filter_upwards [B.in_piece,ae_of_ae_map B.split.measurable_slope.aemeasurable ht] with u hu hh
  exact ⟨B.axes hu,hh u hu rfl⟩

end Series

end Band

end Coordinate

end Sections
end Paper
end
