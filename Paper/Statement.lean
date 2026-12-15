module

public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

/-! # Independent statement for the 24-page manuscript

This file has no dependency on the proof library. Volumes are real volumes,
all convex bodies are closed, and the origin in the weighted theorem is fixed.
The maximum and the infima have separate attainment assertions. -/

open MeasureTheory Set
open scoped Pointwise RealInnerProductSpace symmDiff
noncomputable section
namespace Paper

abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)
def root (n : ℕ) (v : ℝ) : ℝ := v ^ (n : ℝ)⁻¹
def rhs (n : ℕ) (a b z : ℝ) : ℝ := root n z + root n (a*b/z)
def sharp (n : ℕ) (D : ℝ) : ℝ :=
  let x := root n (1-D/2)
  (1-x)^2 / (2*x)
def inverse (n : ℕ) (ε : ℝ) : ℝ :=
  2 * (1 - (1 + ε - Real.sqrt (ε*(2+ε)))^n)

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
def Body (K : Set X) : Prop := IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty
def Based (K : Set X) : Prop := IsCompact K ∧ Convex ℝ K ∧ (0 : X) ∈ interior K

variable [MeasurableSpace X]

def center (μ : Measure X) (K : Set X) := ⨍ x in K, x ∂μ
def align (μ : Measure X) (K : Set X) := -center μ K +ᵥ K
def alignedOverlap (μ : Measure X) (K L : Set X) := μ.real (align μ K ∩ align μ L)
def bestOverlap (μ : Measure X) (K L : Set X) := ⨆ z : X, μ.real (K ∩ (z +ᵥ L))
def laplace (μ : Measure X) (K : Set X) (a : X) := ∫ x in K, Real.exp ⟪a,x⟫ ∂μ
def Ψ (μ : Measure X) (K : Set X) := ⨅ a : X, laplace μ K a
def distance (μ : Measure X) (K L : Set X) := μ.real (align μ K ∆ align μ L)
def deficit (μ : Measure X) (n : ℕ) (K L : Set X) :=
  root n (μ.real (((2:ℝ)⁻¹) • (K+L))) - 1
def deficitAt (μ : Measure X) (n : ℕ) (K L : Set X) (t : ℝ) :=
  root n (μ.real ((1-t) • K + t • L)) - 1

variable [BorelSpace X] [FiniteDimensional ℝ X]

/-- A factor lives in its own vector space with the induced inner product.
For the unweighted statement we also impose its intrinsic centroid condition. -/
def Factor (centered : Bool) (E : Submodule ℝ X) (U : Set X) : Prop :=
  IsCompact U ∧ Convex ℝ U ∧ U ⊆ (E : Set X) ∧
  (0 : E) ∈ interior (E.subtype ⁻¹' U) ∧
  (centered = true → center (volume : Measure E) (E.subtype ⁻¹' U) = 0)

/-- Formula (1.3), including the separate dilation case. IsCompl does not
require orthogonality. The two factors both have positive dimension. -/
def Model (centered : Bool) (K L : Set X) : Prop :=
  (∃ a : ℝ, 0 < a ∧ L = a • K) ∨
  ∃ (E F : Submodule ℝ X) (U W : Set X) (r : ℝ),
    IsCompl E F ∧ E ≠ ⊥ ∧ F ≠ ⊥ ∧ 0 < r ∧ r < 1 ∧
    Factor centered E U ∧ Factor centered F W ∧
    K = U + r • W ∧ L = r • U + W

/-- (1.1). Both comparisons and the attainment of the maximum. -/
def TheoremA : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ K L : Set (Rn n), Body K → Body L →
    let M := bestOverlap volume K L
    let M₀ := alignedOverlap volume K L
    let F := rhs n (volume.real K) (volume.real L)
    0 < M₀ ∧ M₀ ≤ M ∧
    IsGreatest (range fun z : Rn n => volume.real (K ∩ (z +ᵥ L))) M ∧
    F M ≤ F M₀ ∧ F M₀ ≤ root n (volume.real (K+L)) ∧
    (F M = F M₀ ↔ M = M₀)

/-- (1.2). Each of the four sets has its own infimum. -/
def TheoremB : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ K L : Set (Rn n), Based K → Based L →
    let Z := Ψ (volume : Measure (Rn n))
    0 < Z (K ∩ L) ∧
    rhs n (Z K) (Z L) (Z (K ∩ L)) ≤ root n (Z (K+L))

/-- The first half of Theorem C, with no recentering of the inputs. -/
def WeightedEquality : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ K L : Set (Rn n), Based K → Based L →
    let Z := Ψ (volume : Measure (Rn n))
    root n (Z (K+L)) = rhs n (Z K) (Z L) (Z (K ∩ L)) ↔ Model false K L

/-- The other two equality statements with centered factors. -/
def OrdinaryEquality : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ K L : Set (Rn n), Body K → Body L →
    let F := rhs n (volume.real K) (volume.real L)
    let v := root n (volume.real (K+L))
    (v = F (alignedOverlap volume K L) ↔
       Model true (align volume K) (align volume L)) ∧
    (v = F (bestOverlap volume K L) ↔
       Model true (align volume K) (align volume L))

def TheoremC : Prop := WeightedEquality ∧ OrdinaryEquality

/-- Corollary 1.1 and the inverse and interpolation bounds below it. -/
def Stability : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ K L : Set (Rn n), Body K → Body L →
    volume.real K = 1 → volume.real L = 1 →
    let D := distance volume K L
    let ε := deficit volume n K L
    0 ≤ D ∧ D < 2 ∧
    D^2 / (8*(n:ℝ)^2) ≤ sharp n D ∧ sharp n D ≤ ε ∧
    (0 < D → D^2 / (8*(n:ℝ)^2) < sharp n D) ∧ D ≤ inverse n ε ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      min t (1-t) * D^2 / (4*(n:ℝ)^2) ≤ 2 * min t (1-t) * ε ∧
      2 * min t (1-t) * ε ≤ deficitAt volume n K L t

def Example (n : ℕ) (D ε : ℝ) : Prop :=
  ∃ K L : Set (Rn n), Body K ∧ Body L ∧ volume.real K = 1 ∧ volume.real L = 1 ∧
    distance volume K L = D ∧ deficit volume n K L = ε

/-- Sharpness means attainment of the nonlinear bounds and failure of
every larger quadratic coefficient. -/
def EvenSharpness : Prop :=
  ∀ (n : ℕ), 0 < n → Even n →
    (∀ D : ℝ, 0 ≤ D → D < 2 → Example n D (sharp n D)) ∧
    (∀ ε : ℝ, 0 ≤ ε → Example n (inverse n ε) ε) ∧
    (∀ c : ℝ, 1/(8*(n:ℝ)^2) < c →
      ∃ D ε : ℝ, 0 < D ∧ Example n D ε ∧ ε < c*D^2)

end Paper
end
