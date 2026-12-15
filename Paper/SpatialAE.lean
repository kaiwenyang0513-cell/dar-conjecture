module

public import Paper.SupportTransfer
public import Paper.SpatialBlock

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

/-! ## Full graph differentiability at almost every face parameter -/

omit [BorelSpace X] in
theorem sliced_twice (h : G.inside a b) :
    ∀ᵐ z : Rn B.k ∂volume, ∀ᵐ y : Rn B.m ∂volume,
      atFirst z y ∈ B.full.base (G.body a b) →
      DifferentiableAt ℝ (B.full.grad (G.body a b)) (atFirst z y) := by
  have ht := B.full.ae_twice (body_regular h)
  have hp := WithLp.volume_preserving_toLp (Rn B.k) (Rn B.m)
  rw [← hp.map_eq] at ht
  have he := ae_of_ae_map hp.measurable.aemeasurable ht
  rw [Measure.volume_eq_prod] at he
  exact Measure.ae_ae_of_ae_prod he

include S in
theorem joint_twice (h : G.inside a b) :
    ∀ᵐ z : Rn B.k ∂volume, ∀ᵐ u ∂B.normalMeasure,
      u ∈ B.active (a,b,z) → B.Twice u (a,b,z) := by
  filter_upwards [sliced_twice (B:=B) h] with z hz
  have ht := S.transfer (a,b,z) (P:=fun y =>
    atFirst z y ∈ B.full.base (G.body a b) →
      DifferentiableAt ℝ (B.full.grad (G.body a b)) (atFirst z y)) (ae_restrict_of_ae hz)
  filter_upwards [ht] with u hu
  intro hm
  have hx := B.active_valid _ hm
  have hy := B.foot_mem hx
  rw [B.foot_eq hx] at hy
  rw [Twice,B.foot_eq hx]
  exact hu hm hy

def spatialMatrix (B : Band G) (u : X) (p : Param B.k) :=
  Coef.mat B.frame ((outRight B.k B.m).comp ((B.fullHess u p).comp (inRight B.k B.m)))

def Agreement (u : X) (p : Param B.k) :=
  u ∈ B.active p → B.Twice u p ∧ (S.atNormal u).hessian p = spatialMatrix B u p

theorem joint_equality (h : G.inside a b) :
    ∀ᵐ z : Rn B.k ∂volume, ∀ᵐ u ∂B.normalMeasure, S.Agreement u (a,b,z) := by
  filter_upwards [S.joint_twice h] with z hz
  filter_upwards [hz,S.hessian_ae (a,b,z)] with u hd hu
  intro hm
  refine ⟨hd hm,?_⟩
  rw [hu hm,actual,B.right_hessian (B.active_valid _ hm) (hd hm)]
  rfl

end Series

end Band

end Coordinate

end Sections
end Paper
end
