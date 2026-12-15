module

public import Paper.RayConvergence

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

open ConvexVol.Radial Metric SupportSets CutFamily Sections
namespace Area
variable [Nontrivial X] {u x y z : X} {t s a b c r : ℝ}

open Equality
variable {φ : X → ℝ} {σ τ : Measure X}

variable [IsFiniteMeasure σ] [IsFiniteMeasure τ]

open TopologicalSpace
variable {A B : ℕ → NonemptyCompacts X} {P Q : NonemptyCompacts X}
    {νs τs : ℕ → Measure X} [∀ n, IsFiniteMeasure (νs n)]

open Label.Approximation Exterior
variable {f : X → X → ℝ}

/-! ## Hausdorff convergence implies weak convergence of the joint area measures -/

theorem surface_limit (ha : Tendsto A atTop (𝓝 P)) (hw : ∀ i, Window (A i : Set X))
    (hp : Window (P : Set X)) (hf : Continuous (Function.uncurry f)) :
    Tendsto (fun i => surface volume (A i) f) atTop (𝓝 (surface volume P f)) := by
  obtain ⟨M,hm,hM⟩ := jac_eventually ha hw hp
  obtain ⟨S,hs,hS⟩ := Selection.bounded ha
  obtain ⟨C,hC⟩ := ((isCompact_sphere (0:X) 1).prod hs).exists_bound_of_continuousOn hf.continuousOn
  let h (y : X) := S.indicator (fun _ => M * max C 0) y
  have hi : Integrable h volume := (integrable_indicator_iff hs.measurableSet).mpr
    (continuousOn_const.integrableOn_compact hs)
  have hb : ∀ᶠ i in atTop, ∀ᵐ y, ‖rayTest (hw i) f y‖ ≤ h y := by
    filter_upwards [hM] with i hi
    filter_upwards with y
    by_cases hy : y ∈ (A i : Set X)
    · unfold h
      rw [rayTest,indicator_of_mem hy,indicator_of_mem (hS i hy),liftTest,norm_mul]
      apply mul_le_mul (hi y) _ (norm_nonneg _) hm
      exact (hC ((unitNormals volume (hw i)).dir y,project (A i) y)
        ⟨mem_sphere_zero_iff_norm.mpr (dir_unit _ y),
        hS i (project_mem (hw i) y)⟩).trans (le_max_left _ _)
    rw [rayTest,indicator_of_notMem hy,norm_zero]
    exact indicator_nonneg (fun _ _ => mul_nonneg hm (le_max_right _ _)) _
  have hl := tendsto_integral_filter_of_dominated_convergence h
    (Eventually.of_forall fun i => (ray_meas (hw i) hf.measurable).aestronglyMeasurable)
    hb hi (joint_rays ha hw hp hf)
  simpa only [ray_integral] using hl

theorem weak_area (ha : Tendsto A atTop (𝓝 P)) (hw : ∀ i, Window (A i : Set X))
    (hp : Window (P : Set X)) : Weak (fun i => marginal (A i : Set X)) (marginal (P : Set X)) := by
  intro φ hφ
  simp_rw [integral_normal (hw _) hφ,integral_normal hp hφ]
  exact surface_limit ha hw hp (hφ.comp continuous_fst)

end Area

end Paper
end
