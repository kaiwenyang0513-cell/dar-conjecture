module

public import Paper.SparseSeries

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

/-! ## Normal convergence on every bounded complex ball -/

open Metric
variable {A B : Set X} {R : ℝ} [Nontrivial X]

omit [BorelSpace X] in
theorem majorant (μ : Measure X) [μ.IsAddHaarMeasure] (ha : Shape A) (hb : Shape B)
    (hr : 0 ≤ R) (h : A ∪ B ⊆ closedBall 0 R) (j : ℕ) {r : ℝ} (hr' : 0 ≤ r) :
    ‖terms μ A B j‖ * r^(d+j+j) ≤
      ((4 * Real.exp 1 * r)^d * μ.real (closedBall 0 R)) *
      ((4 * Real.exp 1 * R * r^2)^j / j.factorial) := by
  have hn : 0 < d+j := Nat.add_pos_left Module.finrank_pos _
  rw [terms,norm_scalar (E:=Argument X [×(d+j+j)]→L[ℂ] ℂ),norm_inv,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (block_norm μ ha hb hr h j hn) (by positivity)) (by positivity)).trans_eq ?_
  simp only [mul_pow,pow_add,div_eq_mul_inv]
  ring

omit [BorelSpace X] in
theorem entire_radius (μ : Measure X) [μ.IsAddHaarMeasure] (ha : Shape A) (hb : Shape B) :
    (series μ A B).radius = ∞ := by
  obtain ⟨R,hr,h⟩ := (ha.compact.union hb.compact).isBounded.subset_closedBall_lt 0 0
  refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ (fun r => ?_)
  refine ((degrees_inj d).summable_iff ?_).mp ?_
  · intro n hn
    rw [series_zero μ A B hn]
    have hz : ‖(0 : Argument X [×n]→L[ℂ] ℂ)‖ = 0 := norm_zero (E:=Argument X [×n]→L[ℂ] ℂ)
    rw [hz,zero_mul]
  simp only [Function.comp_def,series_term]
  exact Summable.of_nonneg_of_le (fun j => by positivity)
    (fun j => majorant μ ha hb hr.le h j r.coe_nonneg)
    ((Real.summable_pow_div_factorial _).mul_left _)

omit [BorelSpace X] in
theorem entire (μ : Measure X) [μ.IsAddHaarMeasure] (ha : Shape A) (hb : Shape B)
    (z : Argument X) : AnalyticAt ℂ (series μ A B).sum z := by
  have h := entire_radius μ ha hb
  exact ((series μ A B).hasFPowerSeriesOnBall (by rw [h]; exact ENNReal.zero_lt_top)).analyticAt_of_mem
    (by rw [h,eball_top]; exact mem_univ _)

end Moments

end Paper
end
