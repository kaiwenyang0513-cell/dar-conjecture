module

public import Paper.SpatialMeasurable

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

/-! ## The Hessian formula in Proposition 5.2 for each fixed pair of parameters -/

theorem hessian_formula (h : G.inside a b) :
    ∀ᵐ u ∂B.normalMeasure,
      ∀ᵐ z ∂volume.restrict (interior (G.closedFace u B.split.project a b)),
        B.Twice u (a,b,z) ∧ ∀ v : Horizontal B.k B.m,
          ⟪B.fullHess u (a,b,z) v,v⟫ =
          Compound.eval ((S.atNormal u).hessian (a,b,z)) (B.residual u v).ofLp := by
  let : IsFiniteMeasure B.normalMeasure := B.finite_normal S.nonempty
  have he : ∀ᵐ u ∂B.normalMeasure, ∀ᵐ z ∂volume, S.Agreement u (a,b,z) :=
    (Measure.ae_ae_comm (p:=fun u z => S.Agreement u (a,b,z)) (S.agreement_meas h)).mpr
      (S.joint_equality h)
  filter_upwards [he,B.from_raw.ae_le B.in_piece] with u hu hm
  filter_upwards [ae_restrict_of_ae hu,ae_restrict_mem isOpen_interior.measurableSet] with z hz hi
  have hv : u ∈ B.active (a,b,z) := ⟨hm,h,hi⟩
  obtain ⟨hd,hh⟩ := hz hv
  refine ⟨hd,fun v => ?_⟩
  rw [B.spatial hv hd,hh,actual,B.right_hessian (B.active_valid _ hv) hd]
  rfl

end Series

end Band

end Coordinate

end Sections
end Paper
end
