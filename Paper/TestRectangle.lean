module

public import Paper.AngularTests

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

open ConvexVol.Radial Metric SupportSets CutFamily
open scoped ContDiff
open Sections Sections.SmoothBody Matrix Module
open scoped Matrix.Norms.Operator MatrixOrder
namespace NormalChart
variable {X Y I : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [LinearOrder I] [Fintype I]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] {K L D : Set Y} {i j : I} {x v : X}
    {s t r : ℝ} {z : ℝ × X} {u w : Y}
variable {N : NormalChart X Y I}

open WithLp
variable {R : NormalChart X Y I} {a b c : ℝ} {p : ℕ} {A U : Set X} {y : Y}

variable (R : NormalChart X Y I)

variable [Nontrivial Y]

open Compound RegularGauge
variable {B C η δ : ℝ} {n : ℕ}

open Equality Windows
variable {R} {P Z : ℕ → Set Y} {q : ℕ → X}

open DeRham Bochner.Minimum Quadratic
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {Q : Periods X p} {S W : Set X} {β : X → Idx I p → ℝ} {α : Smooth X p}

open Sections.Coordinate
variable {J : Type*} [LinearOrder J] [Fintype J] (d : OrthonormalBasis J ℝ Y)
    {T h₀ γ : ℝ} {j : ℕ} {α₀ : Y → Idx J p → ℝ}

open Sweep
variable {τ : ℕ → Smooth X p} {φ : ℕ → ℕ} {V : Set Y}

variable {g : X → Idx I p → ℝ} {ψ : ℝ → ℝ} {J₀ : Set ℝ}

/-! ## A common integration region for a compact time interval and an inner open set -/

structure TestRegion (R : NormalChart X Y I) (K L : Set Y) (T : ℝ) (J₀ : Set ℝ)
    (W : Set X) (V : Set Y) : Prop where
  track : R.Track K L T
  compact : IsCompact V
  inner : V ⊆ Sweep.region K L T
  times : MeasurableSet J₀
  space : MeasurableSet W
  inside : J₀ ×ˢ W ⊆ R.radialSlab K L T
  cover : R.path K L '' (J₀ ×ˢ W) ⊆ V

def pairing (R : NormalChart X Y I) (K L : Set Y) (W : Set X)
    (f : Y → Idx J p → ℝ) (g : X → Idx I p → ℝ) (s : ℝ) :=
  ∫ x in W, R.spatialPull d (blend K L s) f x ⬝ᵥ g x

def transported (R : NormalChart X Y I) (K L : Set Y) (W : Set X) (ψ : ℝ → ℝ)
    (g : X → Idx I p → ℝ) (y : Y) :=
  R.testOp d K L p ψ y (R.angularTest W g y)

namespace TestRegion
variable (H : R.TestRegion K L T J₀ W V)
include H

omit [FiniteDimensional ℝ X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] in
theorem vanishes (hψ : Function.support ψ ⊆ J₀) (g : X → Idx I p → ℝ)
    (hy : y ∈ V \ R.path K L '' (J₀ ×ˢ W)) :
    R.transported d K L W ψ g y = 0 := by
  have he : R.recordPos K L y ∉ J₀ ×ˢ W := fun h =>
    hy.2 ⟨_,h,H.track.recovers (H.inner hy.1)⟩
  by_cases ht : time K L y ∈ J₀
  · have hw : R.angle y ∉ W := fun hh => he ⟨ht,hh⟩
    rw [transported,angularTest,Function.comp_apply,indicator_of_notMem hw,map_zero]
  have hn : ψ (time K L y) = 0 := by_contradiction fun h => ht (hψ h)
  rw [transported,testOp,hn,zero_div,zero_smul,_root_.zero_apply]

omit [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] in
theorem paired (ψ : ℝ → ℝ) (g : X → Idx I p → ℝ) (f : Y → Idx J p → ℝ)
    (hz : z ∈ J₀ ×ˢ W) :
    R.jac (fderiv ℝ (R.path K L) z) *
      (f (R.path K L z) ⬝ᵥ R.transported d K L W ψ g (R.path K L z)) =
    ψ z.1 * (R.spatialPull d (blend K L z.1) f z.2 ⬝ᵥ g z.2) := by
  have hi : R.angle (R.path K L z) = z.2 := congrArg Prod.snd (H.track.inverse (H.inside hz))
  rw [transported,angularTest,Function.comp_apply,hi,indicator_of_mem hz.2]
  exact H.track.transport_test d (H.inside hz) ψ f _

end TestRegion

end NormalChart
end Paper
end
