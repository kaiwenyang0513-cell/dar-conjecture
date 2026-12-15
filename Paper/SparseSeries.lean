module

public import Paper.MomentBlocks
public import Mathlib.Analysis.Analytic.Inverse
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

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

namespace Moments
open ConvexVol.Volumes

/-! ## Grouping the terms of degrees d + 2j into a power series -/

section sparse
variable {M : ℕ → Type*} [∀ n, Zero (M n)] {f : ℕ → ℕ}

def sparse (f : ℕ → ℕ) (a : ∀ j, M (f j)) (n : ℕ) : M n := by
  classical
  exact if h : n ∈ range f then h.choose_spec ▸ a h.choose else 0

theorem sparse_off (a : ∀ j, M (f j)) {n : ℕ} (hn : n ∉ range f) :
    sparse f a n = 0 := by
  unfold sparse
  rw [dite_eq_right hn]

theorem sparse_on (hf : Function.Injective f) (a : ∀ j, M (f j)) (j : ℕ) :
    sparse f a (f j) = a j := by
  have he (k : ℕ) (h : f k = f j) : (h ▸ a k : M (f j)) = a j := by
    obtain rfl := hf h
    rfl
  unfold sparse
  rw [dite_eq_left (mem_range_self j)]
  exact he _ _

end sparse

variable (μ : Measure X) (A B : Set X)

def terms (j : ℕ) : Argument X [×(d+j+j)]→L[ℂ] ℂ :=
  (j.factorial:ℂ)⁻¹ • block μ A B j

def series : FormalMultilinearSeries ℂ (Argument X) ℂ :=
  sparse (M:=fun n => Argument X [×n]→L[ℂ] ℂ) (fun j => d+j+j) (terms μ A B)

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem degrees_inj (m : ℕ) : Function.Injective (fun j : ℕ => m+j+j) := by
  intro j k h
  dsimp at h
  omega

omit [FiniteDimensional ℝ X] [BorelSpace X] in
theorem series_term (j : ℕ) : series μ A B (d+j+j) = terms μ A B j :=
  sparse_on (M:=fun n => Argument X [×n]→L[ℂ] ℂ) (degrees_inj d) (terms μ A B) j

omit [FiniteDimensional ℝ X] [BorelSpace X] in
theorem series_zero {n : ℕ} (hn : n ∉ range (fun j : ℕ => d+j+j)) :
    series μ A B n = 0 :=
  sparse_off (M:=fun n => Argument X [×n]→L[ℂ] ℂ) (terms μ A B) hn

omit [FiniteDimensional ℝ X] [BorelSpace X] in
theorem series_sum (z : Argument X) :
    (series μ A B).sum z = ∑' j, terms μ A B j (fun _ => z) := by
  unfold FormalMultilinearSeries.sum
  rw [← (degrees_inj d).tsum_eq]
  · simp only [series_term]
  intro n hn
  by_contra h
  exact hn (by dsimp only; rw [series_zero μ A B h]; rfl)

end Moments

end Paper
end
