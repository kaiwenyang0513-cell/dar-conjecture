module

public import Paper.GradientKernel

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

/-! ## The spatial factorization by H = (−D,I) on an interior face -/

theorem factor (hu : u ∈ B.active p) (hd : B.Twice u p) (v r : Horizontal B.k B.m) :
    ⟪B.fullHess u p v,r⟫ =
    ⟪B.chart.hess (B.sliceAt p) (B.horizontal p (B.split.slope u)) (B.residual u v),
      B.residual u r⟫ := by
  have hs : ∀ x y, ⟪B.fullHess u p x,y⟫ = ⟪B.fullHess u p y,x⟫ :=
    B.full.symmetry (body_regular hu.2.1) (B.foot_mem (B.active_valid _ hu)) hd
  have he (v : Horizontal B.k B.m) :
      B.fullHess u p (inRight B.k B.m (B.residual u v)) = B.fullHess u p v := by
    conv => rhs; rw [← B.split_vector hu.1 v]
    rw [map_add,B.kernel hu hd,zero_add]
  rw [B.right_hessian (B.active_valid _ hu) hd]
  simp only [ContinuousLinearMap.comp_apply,right_inner,he,hs _ (inRight _ _ (B.residual u r))]
  exact hs _ _

theorem spatial (hu : u ∈ B.active p) (hd : B.Twice u p) (v : Horizontal B.k B.m) :
    ⟪B.fullHess u p v,v⟫ =
      Compound.eval (B.actual p (B.split.slope u)) (B.residual u v).ofLp := by
  have he : (B.frame.repr (B.residual u v)).ofLp = (B.residual u v).ofLp :=
    funext fun i => EuclideanSpace.basisFun_repr _ _ _ i
  rw [B.factor hu hd,actual,← Coef.quadratic B.frame,he]

end Band

end Coordinate

end Sections
end Paper
end
