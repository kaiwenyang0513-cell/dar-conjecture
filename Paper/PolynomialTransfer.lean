module

public import Paper.RoundedApproximation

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

open WithLp Module
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {b₀ c₀ z₀ : Y} {v : X} {t : ℝ}

open Matrix Compound
open scoped MatrixOrder
variable {I : Type*} [LinearOrder I] [Fintype I] {p m : ℕ}
    {O : Set Y}

namespace Upper
variable (H : Upper X Y) (b : OrthonormalBasis I ℝ Y)
omit [MeasurableSpace X] [BorelSpace X]

open TopologicalSpace
variable {A : ℕ → NonemptyCompacts X} {U₀ : NonemptyCompacts X} {S T : Set Y}
    {f : Y → ℝ}

open Homogeneous
variable {n : ℕ} [NeZero n] {V : Set X → Prop}

/-! ## Interpolation after regularization, then passage to all Borel sets -/

theorem regular_limit {Z : ℕ → Set X} (h : ApproxRounds Z D)
    (hf : Continuous f) (hc : HasCompactSupport f) (p : ℕ) :
    Tendsto (fun k => H.tested b (Z k) p f) atTop (𝓝 (H.tested b D p f)) := by
  obtain ⟨hd,hz,⟨r,hr,hr'⟩,⟨A,P,ha,hp,ht⟩⟩ := h
  subst D
  have he : Z = fun k => (A k : Set X) := funext fun k => (ha k).symm
  subst Z
  exact H.tested_limit b ht hd hz hr hr' hf hc p

def TestPolynomial (V : Set X → Prop) : Prop :=
  ∀ {n : ℕ} [NeZero n] (P : Fin n → Set X), (∀ i, V (P i)) →
    ∀ f : Y → ℝ, Continuous f → HasCompactSupport f → (∀ y, 0 ≤ f y) →
    ∀ p ≤ Fintype.card I, HasPositive (Fintype.card I-p) (weights n)
      (fun c => H.tested b (∑ i, c i • P i) p f)

def DenseClass (V : Set X → Prop) : Prop :=
  ∀ D, Rounded D → ∃ Z : ℕ → Set X, ApproxRounds Z D ∧ ∀ k, V (Z k)

theorem extend_tests (hv : DenseClass V) (h : H.TestPolynomial b V) :
    H.TestPolynomial b Rounded := by
  intro n hn P hp f hf hc h₀ p hi
  choose Z hZ hs using fun i => hv _ (hp i)
  apply HasPositive.limit (l:=atTop (α:=ℕ)) positive_weights
    (fun k => h (fun i => Z i k) (fun i => hs i k) f hf hc h₀ p hi)
  intro c hpos
  exact H.regular_limit b (ApproxRounds.sum (A:=fun k i => Z i k) hZ hpos) hf hc p

theorem polynomial_compact (h : H.TestPolynomial b Rounded)
    (P : Fin n → Set X) (hp : ∀ i, Rounded (P i)) (ho : IsCompact O)
    (hi : p ≤ Fintype.card I) :
    HasPositive (Fintype.card I-p) (weights n)
      (fun c => H.sectionMatrix b (∑ i, c i • P i) p O) := by
  obtain ⟨g,hg⟩ := Cutoffs.exists ho
  exact HasPositive.limit positive_weights
    (fun k => h P hp (g k) (hg.cont k) (hg.compact ho k) (fun y => (hg.bound k y).1) p hi)
    (fun c hc => H.compact_matrix b (rounded_sum hp hc) ho hg p)

theorem polynomial_transfer (hv : DenseClass V) (h : H.TestPolynomial b V) :
    H.Polynomial b := by
  intro n hn P hp O ho hO p hi
  exact HasPositive.limit positive_weights
    (fun C : Compacts O => H.polynomial_compact b (H.extend_tests b hv h) P hp
      (InnerLimit.compact C) hi)
    (fun c hc => H.inner_matrix b (rounded_sum hp hc) ho hO p)

end Upper

end Sections
end Paper
end
