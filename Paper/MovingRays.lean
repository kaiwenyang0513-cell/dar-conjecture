module

public import Paper.ExposedPoint
public import Paper.Exterior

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

open TopologicalSpace
namespace Selection
variable {A : ℕ → NonemptyCompacts X} {P : NonemptyCompacts X} {x u : ℕ → X} {y v : X}

/-! ## Varying convex bodies on fixed rays -/

omit [MeasurableSpace X] [BorelSpace X]

omit [FiniteDimensional ℝ X] in
theorem limit_face (ha : Tendsto A atTop (𝓝 P)) (hx : Tendsto x atTop (𝓝 y))
    (hu : Tendsto u atTop (𝓝 v)) (h : ∀ i, x i ∈ face (A i) (u i)) : y ∈ face P v := by
  have hy := limit_mem ha hx (fun i => (h i).1)
  refine ⟨hy,le_antisymm (le_csSup (P.isCompact.bddAbove_image
    (continuous_const.inner continuous_id).continuousOn) (mem_image_of_mem _ hy)) ?_⟩
  refine csSup_le (P.nonempty.image _) ?_
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨w,hw,hw'⟩ := approximate ha hz
  apply le_of_tendsto_of_tendsto (hu.inner hw') (hu.inner hx)
  refine Eventually.of_forall (fun i => ?_)
  change ⟪u i,w i⟫ ≤ ⟪u i,x i⟫
  rw [(h i).2]
  exact le_csSup ((A i).isCompact.bddAbove_image (continuous_const.inner continuous_id).continuousOn)
    (mem_image_of_mem _ (hw i))

theorem normal_limit (ha : Tendsto A atTop (𝓝 P)) (hx : Tendsto x atTop (𝓝 y))
    (hr : Exterior.Regular P y v)
    (h : ∀ i, ‖u i‖ = 1 ∧ x i ∈ face (A i) (u i)) : Tendsto u atTop (𝓝 v) := by
  refine (isCompact_sphere (0:X) 1).tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall (fun i => mem_sphere_zero_iff_norm.mpr (h i).1)) ?_
  intro w hw hc
  obtain ⟨φ,hφ,ht⟩ := hc.tendsto_subseq
  exact hr.2.2 w (mem_sphere_zero_iff_norm.mp hw)
    (limit_face (ha.comp hφ.tendsto_atTop) (hx.comp hφ.tendsto_atTop) ht (fun i => (h _).2))

theorem point_limit (ha : Tendsto A atTop (𝓝 P)) (hp : Solid (P : Set X))
    (hf : DifferentiableAt ℝ (ht P) v) (hv : ‖v‖ = 1)
    (hu : Tendsto u atTop (𝓝 v)) (h : ∀ i, x i ∈ face (A i) (u i)) :
    Tendsto x atTop (𝓝 (Face.point P v)) := by
  obtain ⟨S,hs,hh⟩ := bounded ha
  refine hs.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall (fun i => hh i (h i).1)) ?_
  intro z _ hc
  obtain ⟨φ,hφ,ht⟩ := hc.tendsto_subseq
  have hz := limit_face (ha.comp hφ.tendsto_atTop) ht (hu.comp hφ.tendsto_atTop) (fun i => h (φ i))
  rw [Face.point_eq hp hf hz,hv,one_smul]

variable [Nontrivial X]

theorem rate_limit (ha : Tendsto A atTop (𝓝 P)) (hw : ∀ i, Window (A i : Set X))
    (hp : Window (P : Set X)) (hy : y ≠ 0) :
    Tendsto (fun i => rate (A i) y) atTop (𝓝 (rate P y)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    by_cases hb' : 0 < b
    · have hn : b⁻¹ • y ∉ (P : Set X) := by
        rw [← mem_smul_set_iff_inv_smul_mem₀ hb'.ne',← rate_le_iff hp hb']
        exact not_le.mpr hb
      filter_upwards [outside ha hn] with i hi
      rw [← mem_smul_set_iff_inv_smul_mem₀ hb'.ne',← rate_le_iff (hw i) hb'] at hi
      exact lt_of_not_ge hi
    exact Eventually.of_forall fun i => (le_of_not_gt hb').trans_lt (rate_pos (hw i) hy)
  intro b hb
  obtain ⟨t,ht,hb'⟩ := exists_between hb
  have ht' := (rate_pos hp hy).trans ht
  have hi : t⁻¹ • y ∈ interior (P : Set X) := by
    rw [Gauge.inside hp,rate_hom hp (inv_pos.mpr ht').le,inv_mul_lt_iff₀ ht',mul_one]
    exact ht
  filter_upwards [inside ha (fun i => (hw i).toSolid) hi] with i hh
  rw [← mem_smul_set_iff_inv_smul_mem₀ ht'.ne',← rate_le_iff (hw i) ht'] at hh
  exact hh.trans_lt hb'

theorem project_limit (ha : Tendsto A atTop (𝓝 P)) (hw : ∀ i, Window (A i : Set X))
    (hp : Window (P : Set X)) (hy : y ≠ 0) :
    Tendsto (fun i => project (A i) y) atTop (𝓝 (project P y)) :=
  ((rate_limit ha hw hp hy).inv₀ (rate_pos hp hy).ne').smul tendsto_const_nhds

end Selection

end Paper
end
