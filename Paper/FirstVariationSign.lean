module

public import Paper.VariationComparison

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Bochner
open Compound
variable {I J : Type*} [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]
    {p : ℕ} {i j k : I} {A B C R : Matrix I I ℝ}

open DeRham
open scoped ContDiff
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Matrix.Norms.Operator MatrixOrder
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x v : X} {f g : X → Y} {u w : Y} {c : X → ℝ} {r : ℝ}

namespace Minimum
open MeasureTheory Quadratic Paper.Bochner.Field Paper.Barrier
variable {K U : Set X} {F : Field X I} {τ h d : X → ℝ} {ε : ℝ}
    {a b : X → Total I} {M : X → Op I} {S : Set (X → Total I)}
variable {V W : X → X} {σ δ : ℝ}
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {D : Differential X I}
variable {g : ℝ → ℝ} {C : ℝ}
variable [Nonempty I] [FiniteDimensional ℝ X] [μ.IsAddHaarMeasure]

/-! ## Sign of the positive-degree variation -/

def penalty (D : Differential X I) (ε : ℝ) (h : X → ℝ) (x : X) :=
  slope ε (h x) * D.level 1 0 x

structure Compatible (F : Field X I) (U : Set X) (h : X → ℝ) (ε : ℝ) (M : X → Op I)
    (D : Differential X I) : Prop where
  domain : Defining U h
  patch : Patch F U M (Paper.Barrier.root ε ∘ h)
  regular : D.Regular (closure U)
  boundary : ∀ x ∈ closure U, ContDiffAt ℝ ∞ F.co x
  smooth : ∀ x ∈ U, ContDiffAt ℝ ∞ (penalty D ε h) x
  barrier : ∀ x ∈ U, F.Barrier (penalty D ε h) x
  speed : ∀ x ∈ U, ∀ z : Total I, D.changeOp 1 0 x z = M x (F.change x z)

omit [Nonempty I] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem Compatible.match_rate (G : Compatible F U h ε M D) (a : X → Total I) :
    EqOn (D.rate ε h M a 1 0) (variation F M (penalty D ε h) a) U := by
  intro x hx
  unfold Differential.rate costRate moment variation penalty
  rw [base,G.speed x hx]
  ring

def energyMinimum (μ : Measure X) (U : Set X) (h : X → ℝ) (ε : ℝ) (M : X → Op I)
    (S : Set (X → Total I)) :=
  least (μ.restrict U) M (rescale (Paper.Barrier.root ε ∘ h) '' S)

theorem first_variation_sign (G : Compatible F U h ε M D) (he : 0 < ε)
    (hp : 0 < p) (hs : Class F U p S)
    (hc : D.Deformations μ U h ε M (rescale (Paper.Barrier.root ε ∘ h) '' S) g)
    (hl : ∀ᶠ s in 𝓝[>] (0:ℝ), C ≤ (g s - energyMinimum μ U h ε M S)/s) :
    C ≤ 0 := by
  obtain ⟨a,ha,hw⟩ := harmonic_minimum μ G.patch hs
  obtain ⟨hm,hi,hb⟩ := hc.first_variation G.domain he G.patch.uniform ha
    G.regular G.patch.metric hl
  have hv := hi.congr_fun (G.match_rate a) G.domain.opened.measurableSet
  rw [setIntegral_congr_fun G.domain.opened.measurableSet (G.match_rate a)] at hb
  exact hb.trans (global_bound G.patch G.domain he hp G.boundary G.smooth G.barrier
    ha.finite hw hv hm)

end Minimum

end Bochner
end Paper
end
