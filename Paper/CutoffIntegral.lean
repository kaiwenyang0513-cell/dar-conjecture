module

public import Paper.SlopeCutoffs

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

/-! ## Testing on compact sets by dominated convergence -/

namespace Cutoffs
variable {g : ℕ → Y → ℝ}
omit [FiniteDimensional ℝ Y] [InnerProductSpace ℝ Y] in
theorem dominated (h : Cutoffs O g) {ν : Measure Y} {f : Y → ℝ} {w : Y → Y}
    (hf : Integrable f ν) (hw : AEMeasurable w ν) :
    Tendsto (fun k => ∫ y, g k (w y) * f y ∂ν) atTop
      (𝓝 (∫ y, (O.indicator (fun _ => (1:ℝ)) (w y)) * f y ∂ν)) := by
  apply tendsto_integral_of_dominated_convergence (fun y => ‖f y‖)
  · intro k
    exact ((h.cont k).measurable.comp_aemeasurable hw).aestronglyMeasurable.mul
      hf.aestronglyMeasurable
  · exact hf.norm
  · intro k
    filter_upwards with y
    rw [norm_mul,Real.norm_of_nonneg (h.bound k _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (h.bound k _).2
  filter_upwards with y
  exact (h.limit _).mul_const _

theorem volume_limit (h : Cutoffs O g) (ho : IsCompact O) :
    Tendsto (fun k => ∫ y, g k y) atTop (𝓝 (volume.real O)) := by
  let W := cthickening 1 O
  have hw : IsCompact W := ho.cthickening
  have hf : Integrable (W.indicator fun _ => (1:ℝ)) (volume : Measure Y) :=
    (integrable_indicator_iff hw.measurableSet).mpr
      (continuousOn_const.integrableOn_compact hw)
  have hl := h.dominated hf aemeasurable_id
  have he (k : ℕ) (y : Y) : g k (id y) * W.indicator (fun _ => (1:ℝ)) y = g k y := by
    by_cases hy : y ∈ W
    · rw [indicator_of_mem hy,mul_one,id]
    have hz : g k y = 0 := by_contra fun hn => hy (h.supp k hn)
    simp [hz]
  have ht (y : Y) : O.indicator (fun _ => (1:ℝ)) (id y) * W.indicator (fun _ => (1:ℝ)) y =
      O.indicator (fun _ => (1:ℝ)) y := by
    by_cases hy : y ∈ O
    · rw [indicator_of_mem (show y ∈ W from self_subset_cthickening _ hy),mul_one,id]
    simp [hy]
  simpa only [he,ht,integral_indicator ho.measurableSet,setIntegral_const,smul_eq_mul,mul_one] using hl

end Cutoffs

end Sections
end Paper
end
