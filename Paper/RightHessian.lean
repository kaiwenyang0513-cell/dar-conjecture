module

public import Paper.RightBlock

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

omit [BorelSpace X]

/-! ## Restricting the derivative of the full slope to the second block -/

def foot (u : X) (p : Param B.k) :=
  B.full.F.proj (B.record u p)

def fullHess (u : X) (p : Param B.k) :=
  B.full.hess (G.body p.1 p.2.1) (B.foot u p)

def Twice (u : X) (p : Param B.k) :=
  DifferentiableAt ℝ (B.full.grad (G.body p.1 p.2.1)) (B.foot u p)

omit [FiniteDimensional ℝ X] [MeasurableSpace X] in
theorem body_regular (h : G.inside a b) : Rounded (G.body a b) :=
  ⟨(G.window h).toSolid,G.padded h⟩

theorem foot_mem (hu : u ∈ B.valid p) :
    B.foot u p ∈ B.full.base (G.body p.1 p.2.1) :=
  B.full.over_interior (body_regular hu.2.1) (B.direction hu.1) (B.record_face hu).1

theorem foot_eq (hu : u ∈ B.valid p) :
    B.foot u p = atFirst p.2.2 (B.horizontal p (B.split.slope u)) := by
  rw [horizontal,B.decode_slope hu.1]
  exact congrArg (toLp 2) (Prod.ext (B.record_face hu).2 rfl)

theorem right_hessian (hu : u ∈ B.valid p) (hd : B.Twice u p) :
    B.chart.hess (B.sliceAt p) (B.horizontal p (B.split.slope u)) =
      (outRight B.k B.m).comp ((B.fullHess u p).comp (inRight B.k B.m)) := by
  let y₀ := B.horizontal p (B.split.slope u)
  have hb : y₀ ∈ B.chart.base (B.sliceAt p) := (B.lift_gradient
    (show B.split.slope u ∈ B.closedLabels p from ⟨u,hu,rfl⟩)).1
  have hx : atFirst p.2.2 y₀ ∈ B.full.base (G.body p.1 p.2.1) :=
    B.foot_eq hu ▸ B.foot_mem hu
  have hf : HasFDerivAt (B.full.grad (G.body p.1 p.2.1)) (B.fullHess u p)
      (atFirst p.2.2 y₀) := by
    have he : B.foot u p = atFirst p.2.2 y₀ := B.foot_eq hu
    rw [← he]
    exact hd.hasFDerivAt
  have hq := (outRight B.k B.m).hasFDerivAt.comp y₀
    (hf.comp y₀ (derivative_first p.2.2 y₀))
  apply HasFDerivAt.fderiv
  apply hq.congr_of_eventuallyEq
  filter_upwards [isOpen_interior.mem_nhds hb,
    (derivative_first p.2.2 y₀).continuousAt.tendsto.eventually
      (isOpen_interior.mem_nhds hx)] with y hy hy'
  exact B.slice_gradient (body_regular hu.2.1) (B.regular ⟨_,hu⟩) hy hy'

end Band

end Coordinate

end Sections
end Paper
end
