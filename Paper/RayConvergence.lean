module

public import Paper.MinkowskiRigidity
public import Paper.ConeTest
public import Paper.MovingRays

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

/-! ## Raywise convergence of positions, unit normals and area factors -/

theorem joint_rays (ha : Tendsto A atTop (𝓝 P)) (hw : ∀ i, Window (A i : Set X))
    (hp : Window (P : Set X)) (hf : Continuous (Function.uncurry f)) :
    ∀ᵐ y, Tendsto (fun i => rayTest (hw i) f y) atTop (𝓝 (rayTest hp f y)) := by
  have hn : ∀ᵐ y, y ≠ (0:X) := measure_eq_zero_iff_ae_notMem.mp (measure_singleton _)
  filter_upwards [hn,regular hp,ae_all_iff.mpr (fun i => regular (hw i)),
    Selection.membership ha (fun i => (hw i).toSolid)] with y hy hr hs hm
  by_cases he : y ∈ (P : Set X)
  · have hl := Selection.project_limit ha hw hp hy
    have hv := Selection.normal_limit (u:=fun i => dir (hw i) y) ha hl hr
      (fun i => ⟨(hs i).2.1,(hs i).1⟩)
    have ht := hv.inner (𝕜:=ℝ) hl
    rw [hr.1.2] at ht
    have h₀ := ht_pos hp (norm_ne_zero_iff.mp (hr.2.1.trans_ne one_ne_zero))
    have hj : Tendsto (fun i => jacobian (unitNormals volume (hw i)) y) atTop
        (𝓝 (jacobian (unitNormals volume hp) y)) :=
      tendsto_const_nhds.div (ht.congr (fun i => (hs i).1.2)) h₀.ne'
    rw [rayTest,indicator_of_mem he]
    apply (hj.mul ((hf.tendsto _).comp (hv.prodMk_nhds hl))).congr'
    filter_upwards [hm] with i hi
    rw [rayTest,indicator_of_mem (hi.mpr he)]
    rfl
  rw [rayTest,indicator_of_notMem he]
  apply EventuallyEq.tendsto
  filter_upwards [hm] with i hi
  rw [rayTest,indicator_of_notMem (mt hi.mp he)]

theorem jac_eventually (ha : Tendsto A atTop (𝓝 P)) (hw : ∀ i, Window (A i : Set X))
    (hp : Window (P : Set X)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ k in atTop, ∀ y, ‖jacobian (unitNormals volume (hw k)) y‖ ≤ M := by
  obtain ⟨r,hr,hl⟩ := ht_lower hp
  refine ⟨d/(r/2),by positivity,?_⟩
  filter_upwards [Metric.tendsto_nhds.mp ha _ (half_pos hr)] with k hk
  intro y
  rw [Real.norm_eq_abs,abs_of_nonneg (jac_nonneg _ _),jacobian]
  apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (half_pos hr)
  have hu := dir_unit (unitNormals volume (hw k)) y
  have hh := hl ((unitNormals volume (hw k)).dir y)
  have he := support_dist (hw k).toSolid hp.toSolid hu
  rw [Real.norm_eq_abs] at he
  rw [hu,mul_one] at hh
  linarith only [hh,hk,(abs_le.mp he).1]

end Area

end Paper
end
