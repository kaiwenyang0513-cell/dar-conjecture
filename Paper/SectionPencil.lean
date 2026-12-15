module

public import Paper.SectionPolynomial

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

/-! ## The polynomial for a two-body pencil includes its endpoint -/

def firstVec : Fin 2 → ℝ := ![1,0]
def secondVec : Fin 2 → ℝ := ![0,1]

theorem pencil (hk : Rounded K) (hl : Rounded L)
    (ho : MeasurableSet O) (hO : Bornology.IsBounded O) (hp : p ≤ Fintype.card I) :
    ∃ C : Exponent (Fin 2) (Fintype.card I-p) → Matrix (Idx I p) (Idx I p) ℝ,
      value C firstVec = H.sectionMatrix b K p O ∧
      ∀ t : ℝ, 0 ≤ t → value C (firstVec+t • secondVec) = H.sectionMatrix b (K+t • L) p O := by
  have hr (i : Fin 2) : Rounded (![K,L] i) := by fin_cases i; exact hk; exact hl
  obtain ⟨C,_,he⟩ := H.polynomial b ![K,L] hr O ho hO p hp
  have hh (t : ℝ) (ht : 0 ≤ t) :
      value C (firstVec+t • secondVec) = H.sectionMatrix b (K+t • L) p O := by
    have hw : firstVec+t • secondVec ∈ weights 2 := by
      refine ⟨?_,0,?_⟩
      · intro i
        fin_cases i <;> simp [firstVec,secondVec,ht]
      · simp [firstVec,secondVec]
    simpa [Fin.sum_univ_two,firstVec,secondVec] using he hw
  exact ⟨C,by simpa only [zero_smul,add_zero,zero_smul_set hl.ne] using hh 0 le_rfl,hh⟩

end Upper

end Sections
end Paper
end
