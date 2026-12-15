module

public import Paper.TimeFamily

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

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {s t r σ : ℝ} {A : Set ℝ}

namespace Family
variable {G : Family X I} {D : Differential X I} [μ.IsAddHaarMeasure]

/-! ## Decrease for positive degree, with the vanishing boundary density -/

theorem Back.lower (h : G.Back μ A ε t σ) (he : 0 < ε)
    (hs : ∀ v ∈ A, ∃ F D, G.Slice ε p v F D) :
    ReverseBound (G.minimum μ ε) A t σ := by
  obtain ⟨K,w,Q,hm,hp,hb⟩ := h
  obtain ⟨B,hB,hh⟩ := hm.reverse_bound he hp μ
  refine ⟨B,hB,?_⟩
  filter_upwards [hb,hh] with s hi ht hv
  obtain ⟨F,D,hs'⟩ := hs _ hv
  have hP := hs'.compatible.patch
  obtain ⟨hk,hl⟩ := hi hv
  exact ht _ hP.opened hk (fun _ hx => hx) hP.uniform _ (hP.trials hs'.closed) _ hl

variable [Nonempty I] [FiniteDimensional ℝ X]

theorem Slice.upper (h : G.Slice ε p t F D) (he : 0 < ε) (hp : 0 < p)
    (hc : G.Forth μ ε t D) {c : ℝ}
    (hl : ∀ᶠ s in 𝓝[>] (0:ℝ), c ≤ (G.minimum μ ε (t+s) - G.minimum μ ε t)/s) :
    c ≤ 0 :=
  first_variation_sign h.compatible he hp h.closed hc hl

theorem weighted_decrease (he : 0 < ε) (hp : 0 < p) (hj : A.OrdConnected)
    (hs : ∀ t ∈ A, ∃ F D, G.Slice ε p t F D ∧ (∀ v ∈ A, t < v → G.Forth μ ε t D))
    (hb : ∀ t ∈ A, ∀ σ : ℝ, σ = 1 ∨ σ = -1 → G.Back μ A ε t σ) :
    AntitoneOn (G.minimum μ ε) A := by
  refine Paper.Barrier.antitone hj (fun t ht σ hσ =>
    (hb t ht σ hσ).lower he (p:=p) fun v hv => ?_) ?_
  · obtain ⟨F,D,h,_⟩ := hs _ hv
    exact ⟨F,D,h⟩
  intro t ht v hv htv c hl
  obtain ⟨F,D,h,hf⟩ := hs _ ht
  exact h.upper he hp (hf _ hv htv) hl

end Family

end Minimum

end Bochner
end Paper
end
