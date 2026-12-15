module

public import Paper.AmbientForms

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

open Area FaceGrowth
variable [Nontrivial X] {p : ℕ} {t : ℝ}

open Matrix
open scoped MatrixOrder
variable {I : Type*} [LinearOrder I] [Fintype I] (c : OrthonormalBasis I ℝ X)

/-! ## The principal-curvature sum and the inverse-form expression

The ambient matrix includes the normal direction, on which its value
is zero. Terms using that direction make no contribution. -/

theorem principal_curvatures (G : Generators K L) (h : G.inside a b) :
    ∀ᵐ z ∂law (G.body a b),
      let D := G.body a b
      let A := Coef.mat c (shape D z.1 z.2)
      DifferentiableAt ℝ (Gauge.normal D) z.2 ∧ shape D z.1 z.2 z.1 = 0 ∧
      (∃ (Q : Matrix I I ℝ) (κ : I → ℝ), Qᵀ * Q = 1 ∧ Qᵀ*A*Q = diagonal κ ∧
        (∀ i, 0 ≤ κ i) ∧ ∀ p (α : Idx I p → ℝ), energy A α =
          ∑ s, ((Compound.lift p Qᵀ *ᵥ α) s)^2 * ∏ i, κ (pick s i)) ∧
      ∀ p (α : Idx I p → ℝ) (r : ℝ), Bound (Compound.lift p A)
        (Compound.lift p A *ᵥ α) r ↔ energy A α ≤ r := by
  filter_upwards [normal_shape c G h,Area.supported (G.window h)] with z hz hu
  exact ⟨hz.1,by simp only [shape,ContinuousLinearMap.comp_apply,tangent_self hu.1,map_zero],
    principal_formula hz.2,fun p _ _ => bound_iff (lift_psd p hz.2)⟩

end Coordinate

end Sections
end Paper
end
