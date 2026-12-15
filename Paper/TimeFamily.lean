module

public import Paper.ReverseEnergy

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

/-! ## A family of weighted variational problems -/

structure Family (X I : Type*) [LinearOrder I] [Fintype I] where
  depth : ℝ × X → ℝ
  matrix : ℝ × X → Op I
  forms : ℝ → Set (X → Total I)

namespace Family
variable (G : Family X I)

def domain (t : ℝ) := {x | 0 < G.depth (t,x)}
def scalar (ε t : ℝ) := Paper.Barrier.root ε ∘ (fun x => G.depth (t,x))
def admissible (ε t : ℝ) := rescale (G.scalar ε t) '' G.forms t
def minimum (μ : Measure X) (ε t : ℝ) :=
  least (μ.restrict (G.domain t)) (fun x => G.matrix (t,x)) (G.admissible ε t)
def levelPath (t σ : ℝ) (z : ℝ × X) := G.depth (t+σ*z.1,z.2)
def metricPath (t σ : ℝ) (z : ℝ × X) := G.matrix (t+σ*z.1,z.2)

structure Slice (ε : ℝ) (p : ℕ) (t : ℝ) (F : Field X I)
    (D : Differential X I) : Prop where
  compatible : Compatible F (G.domain t) (fun x => G.depth (t,x)) ε (fun x => G.matrix (t,x)) D
  closed : Class F (G.domain t) p (G.forms t)

def Back (μ : Measure X) (A : Set ℝ) (ε t σ : ℝ) : Prop :=
  ∃ (K : Set X) (w : ℝ × X → ℝ) (Q : ℝ × X → Op I),
    Motion K (G.levelPath t σ) w (G.metricPath t σ) Q ∧
    (∀ x ∈ K, ∀ z : Total I, z ≠ 0 → 0 < z ⬝ᵥ G.metricPath t σ (0,x) z) ∧
    ∀ᶠ s in 𝓝[>] (0:ℝ), t+σ*s ∈ A →
      G.domain (t+σ*s) ⊆ K ∧ ∀ b ∈ G.admissible ε (t+σ*s),
        G.minimum μ ε t ≤ value (μ.restrict (G.domain (t+σ*s)))
          (Paper.Barrier.ratio ε (G.levelPath t σ) w s • fun x => Q (s,x)) b

def Forth (μ : Measure X) (ε t : ℝ) (D : Differential X I) :=
  D.Deformations μ (G.domain t) (fun x => G.depth (t,x)) ε (fun x => G.matrix (t,x))
    (G.admissible ε t) (fun s => G.minimum μ ε (t+s))

end Family

end Minimum

end Bochner
end Paper
end
