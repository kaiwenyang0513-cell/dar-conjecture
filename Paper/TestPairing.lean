module

public import Paper.TestRectangle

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

/-! ## Spatial tests as ambient weak pairings -/

namespace TestRegion
variable (H : R.TestRegion K L T J₀ W V)
include H

theorem transported_pair (hg : Measurable g) (hg' : MemLp g 2 (volume.restrict W))
    (hψ : Continuous ψ) (hp : Function.support ψ ⊆ J₀) (hf : MemLp α₀ 2 volume) :
    IntegrableOn (fun s => ψ s * R.pairing d K L W α₀ g s) J₀ ∧
    (∫ y in V, α₀ y ⬝ᵥ R.transported d K L W ψ g y) =
      ∫ s in J₀, ψ s * R.pairing d K L W α₀ g s := by
  let F (y : Y) := α₀ y ⬝ᵥ R.transported d K L W ψ g y
  let B := J₀ ×ˢ W
  let G (z : ℝ × X) := R.jac (fderiv ℝ (R.path K L) z) * F (R.path K L z)
  have hb := H.times.prod H.space
  have hi : IntegrableOn F V := dot_mem (hf.restrict V)
    (H.track.transported_mem d H.compact H.inner H.space hg hg' hψ)
  have he : (∫ y in V, F y) = ∫ y in R.path K L '' B, F y := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero H.compact.measurableSet H.cover ?_
    intro y hy
    unfold F
    rw [H.vanishes d hp g hy,dotProduct_zero]
  obtain ⟨h₁,h₂⟩ := R.change_real hb (H.track.injective.mono H.inside)
    (fun _ hz => H.track.path_deriv (H.inside hz)) F
  have hG : Integrable G ((volume.restrict J₀).prod (volume.restrict W)) := by
    rw [Measure.prod_restrict]
    exact h₁.mp (hi.mono_set H.cover)
  have hv : EqOn (fun s => ∫ x in W, G (s,x)) (fun s => ψ s * R.pairing d K L W α₀ g s) J₀ := by
    intro s hs
    dsimp only [pairing]
    rw [← integral_const_mul]
    exact setIntegral_congr_fun H.space fun x hx => H.paired d ψ g α₀ (z:=(s,x)) ⟨hs,hx⟩
  refine ⟨IntegrableOn.congr_fun hG.integral_prod_left hv H.times,he.trans (h₂.trans ?_)⟩
  rw [Measure.volume_eq_prod,← Measure.prod_restrict,integral_prod G hG]
  exact setIntegral_congr_fun H.times hv

end TestRegion

end NormalChart
end Paper
end
