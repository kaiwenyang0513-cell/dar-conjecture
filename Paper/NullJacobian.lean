module

public import Paper.GradientLocality
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Hausdorff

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

namespace Change
open scoped NNReal
variable {f : X → X} {A : X → X →L[ℝ] X} {S V : Set X}

/-! ## The two null-set estimates in the change of variables -/

theorem null_lip (μ : Measure X) [μ.IsAddHaarMeasure] {C : ℝ≥0} (hl : LipschitzOnWith C f S)
    (hn : μ S = 0) : μ (f '' S) = 0 := by
  have hh := (Measure.absolutelyContinuous_isAddHaarMeasure (μH[d]) μ) hn
  apply (Measure.absolutelyContinuous_isAddHaarMeasure μ (μH[d]))
  exact le_zero_iff.mp ((hl.hausdorffMeasure_image_le (by positivity : 0 ≤ (d:ℝ))).trans
    (by rw [hh,mul_zero]))

theorem expansion (μ : Measure X) [μ.IsAddHaarMeasure] (A : X →L[ℝ] X) :
    ∃ r : ℝ≥0, r ≠ 0 ∧ (A.det ≠ 0 → ∀ S : Set X, ∀ f : X → X,
      ApproximatesLinearOn f A S r → μ (f '' S) = 0 → μ S = 0) := by
  by_cases h : A.det = 0
  · exact ⟨1,one_ne_zero,fun hh => (hh h).elim⟩
  obtain ⟨m,hm,hlt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp
    (ENNReal.ofReal_pos.mpr (abs_pos.mpr h))
  obtain ⟨r,hr,hr'⟩ :=
    ((mul_le_addHaar_image_of_lt_det μ A hlt).and self_mem_nhdsWithin).exists
  refine ⟨r,(show 0 < r from hr').ne',fun _ S f hf hz => ?_⟩
  exact (mul_eq_zero.mp (le_zero_iff.mp ((hr S f hf).trans_eq hz))).resolve_left hm.ne'

theorem regular_null (μ : Measure X) [μ.IsAddHaarMeasure]
    (hd : ∀ x ∈ S, HasFDerivAt f (A x) x) (hn : μ (f '' S) = 0) :
    μ {x ∈ S | (A x).det ≠ 0} = 0 := by
  let U := {x ∈ S | (A x).det ≠ 0}
  rcases eq_empty_or_nonempty U with he | hu
  · rw [show {x ∈ S | (A x).det ≠ 0} = ∅ from he,measure_empty]
  choose r hr hq using expansion μ
  obtain ⟨T,B,_,hs,hB,he⟩ :=
    exists_closed_cover_approximatesLinearOn_of_hasFDerivWithinAt f U A
      (fun x hx => (hd x hx.1).hasFDerivWithinAt) r hr
  have hi (n : ℕ) : μ (U ∩ T n) = 0 := by
    obtain ⟨y,hy,hey⟩ := he hu n
    exact hq _ (by rw [hey]; exact hy.2) _ _ (hB n)
      (measure_mono_null (image_mono (fun _ hx => hx.1.1)) hn)
  exact measure_mono_null (show U ⊆ ⋃ n, U ∩ T n by
    rw [← inter_iUnion]; exact subset_inter (Subset.refl _) hs) (measure_iUnion_null hi)

end Change

end Sections
end Paper
end
