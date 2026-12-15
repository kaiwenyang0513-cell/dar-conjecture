module

public import Paper.ConeTest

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

open ConvexVol.Radial Metric SupportSets CutFamily

namespace Label
open Real Scalar
variable {s : ℝ} {m j : ℕ}

namespace Approximation
open Side TopologicalSpace Zonoid Exterior
open scoped ContDiff
variable {Z O : Set X} {a : ℝ} {x u : X} {w : X → ℝ}

variable [Nontrivial X] (A : Approximation s K L Z)
    {o : Side} {g : X → ℝ} {J : Set X}

/-! ## Uniform control of the cone area factors -/

theorem area_bound (hd : Window D) (ha : 0 < a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i y, ‖jacobian (unitNormals volume (A.windows hd a i)) y‖ ≤ M := by
  obtain ⟨r,hr,hh⟩ := ht_lower hd
  refine ⟨(d:ℝ)/r,by positivity,fun i y => ?_⟩
  rw [Real.norm_eq_abs,abs_of_nonneg (jac_nonneg _ _),jacobian]
  apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) hr
  let n := unitNormals volume (A.windows hd a i)
  have hb := hh (n.dir y)
  rw [dir_unit n,mul_one] at hb
  exact hb.trans (A.lower hd ha.le i _)

set_option maxHeartbeats 600000 in
theorem sample_bound (hd : Window D) (hz : Window Z) (ha : 0 < a)
    (hw : Continuous w) (hg : Continuous g) (O : Set X) :
    ∃ B : X → ℝ, Integrable B volume ∧
      ∀ i, ∀ᵐ y, ‖A.sample hd a w (O.indicator g) i y‖ ≤ B y := by
  obtain ⟨M,hM,hj⟩ := A.area_bound hd ha
  obtain ⟨C,hC⟩ := ((isCompact_sphere (0:X) 1).prod hd.compact).exists_bound_of_continuousOn
    (show Continuous (fun p : X × X => w p.1 * g p.2) from
      (hw.comp continuous_fst).mul (hg.comp continuous_snd)).continuousOn
  obtain ⟨B,hB,hs⟩ := Selection.bounded (A.sums hd hz ha)
  refine ⟨B.indicator (fun _ => M * max C 0),?_,fun i => ?_⟩
  · exact (integrable_indicator_iff hB.measurableSet).mpr
      (continuous_const.continuousOn.integrableOn_compact hB)
  have h₀ : ∀ᵐ y, y ≠ (0:X) := measure_eq_zero_iff_ae_notMem.mp (measure_singleton _)
  filter_upwards [h₀] with y hy
  rw [sample,rayTest]
  by_cases hm : y ∈ D+a • A.body i
  · rw [indicator_of_mem hm,indicator_of_mem (hs i hm),liftTest,norm_mul]
    apply mul_le_mul (hj i y) _ (norm_nonneg _) hM
    let t := A.locate D a i (project (D+a • A.body i) y)
    let u := dir (A.windows hd a i) y
    change ‖w u * O.indicator g t‖ ≤ max C 0
    by_cases ht : t ∈ O
    · rw [indicator_of_mem ht]
      exact (hC (u,t) ⟨mem_sphere_zero_iff_norm.mpr (dir_unit _ _),
        (A.spec hd a (Gauge.projected (A.windows hd a i) hy)).1⟩).trans (le_max_left _ _)
    rw [indicator_of_notMem ht,mul_zero,norm_zero]
    exact le_max_right _ _
  rw [indicator_of_notMem hm,norm_zero]
  exact indicator_nonneg (fun _ _ => mul_nonneg hM (le_max_right _ _)) _

end Approximation

end Label

end Paper
end
