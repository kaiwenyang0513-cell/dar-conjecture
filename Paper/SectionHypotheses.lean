module

public import Paper.SignedSlopes
public import Paper.SimultaneousRays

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

open Homogeneous
variable {n : ℕ} [NeZero n] {U : Set (Fin n → ℝ)}

/-! ## Statements of the polynomial and root assertions of Lemma 5.1

Interpolation uses positive combinations, while the constant term
also uses a single nonzero coefficient.
The root assertion refers to densities against the same measure. -/

def weights (n : ℕ) := {a : Fin n → ℝ | 0 ≤ a ∧ ∃ i, 0 < a i}

def Polynomial : Prop :=
  ∀ {n : ℕ} [NeZero n] (P : Fin n → Set X), (∀ i, Rounded (P i)) →
  ∀ (O : Set Y), MeasurableSet O → Bornology.IsBounded O →
  ∀ p ≤ Fintype.card I, HasPositive (Fintype.card I-p) (weights n)
    (fun a => H.sectionMatrix b (∑ i, a i • P i) p O)

theorem Polynomial.strict (h : H.Polynomial b) (P : Fin n → Set X) (hp : ∀ i, Rounded (P i))
    (O : Set Y) (ho : MeasurableSet O) (hO : Bornology.IsBounded O)
    (p : ℕ) (hi : p ≤ Fintype.card I) :
    HasPositive (Fintype.card I-p) (strictly (Fin n))
      (fun a => H.sectionMatrix b (∑ i, a i • P i) p O) := by
  obtain ⟨C,hC,he⟩ := h P hp O ho hO p hi
  exact ⟨C,hC,fun _ ha => he ⟨fun i => (ha i).le,0,ha 0⟩⟩

def Roots : Prop :=
  ∀ (K L : Set X), Rounded K → Rounded L →
  ∀ (O : Set Y), MeasurableSet O → Bornology.IsBounded O →
  ∀ (ν : Measure Y) [IsFiniteMeasure ν], ∀ p < Fintype.card I,
  ∀ (ω : Idx I p → ℝ), Simple ω →
  ∀ A B C, Field ν O (H.sectionMatrix b K p) A → Field ν O (H.sectionMatrix b L p) B →
  Field ν O (H.sectionMatrix b (K+L) p) C →
  ∀ᵐ z ∂ν.restrict O,
    Compound.eval (A z) ω ^ (((Fintype.card I-p:ℕ):ℝ)⁻¹) +
      Compound.eval (B z) ω ^ (((Fintype.card I-p:ℕ):ℝ)⁻¹) ≤
        Compound.eval (C z) ω ^ (((Fintype.card I-p:ℕ):ℝ)⁻¹)

theorem field_of_ac (hd : Rounded D) (ho : MeasurableSet O) (hO : Bornology.IsBounded O)
    (p : ℕ) {ν : Measure Y} [SigmaFinite ν]
    (hc : ∀ T ⊆ O, MeasurableSet T → ν T = 0 → H.measure D T = 0) :
    ∃ A, Field ν O (H.sectionMatrix b D p) A := by
  choose f hm hi he using (fun i j : Idx I p => H.entry_density b hd ho hO i j hc)
  exact ⟨fun z => Matrix.of fun i j => f i j z,hm,hi,
    fun T ht hm i j => (he i j T ht hm).symm⟩

end Upper

open Homogeneous

theorem zero_coefficients {J R : Type*} [Fintype J] [DecidableEq J] {q : ℕ}
    {C : Exponent J q → Matrix R R ℝ} (hc : ∀ r, (C r).PosSemidef)
    (he : value C 1 = 0) (a : J → ℝ) : value C a = 0 := by
  have hz (r : Exponent J q) : C r = 0 :=
    le_antisymm ((coefficient_le hc r).trans_eq he) (Matrix.nonneg_iff_posSemidef.mpr (hc r))
  simp only [value,hz,smul_zero,Finset.sum_const_zero]

end Sections
end Paper
end
