module

public import Paper.Lists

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

namespace Test

/-! ## The part of the intersection loss coming from P inside Q -/

variable [Nontrivial X] {f g : Test X}

omit [MeasurableSpace X] [BorelSpace X] in
theorem common_ray (hk : Window K) (hd : Window D) (hs : D ⊆ K)
    {y : X} (hy : y ∈ K) (hz : project K y ∈ D) :
    y ∈ D ∧ project D y = project K y := by
  have hm : y ∈ D := by
    have hi := hd.convex.smul_mem_of_zero_mem (interior_subset hd.zero) hz
      (show rate K y ∈ Icc (0:ℝ) 1 from ⟨rate_nonneg hk y,(rate_iff hk).mpr hy⟩)
    rwa [reconstruct hk] at hi
  refine ⟨hm,?_⟩
  by_cases he : y = 0
  · simp [he,project]
  have h1 : rate D y ≤ rate K y :=
    (rate_le_iff hd (rate_pos hk he)).mpr ⟨project K y,hz,reconstruct hk y⟩
  have h2 : rate K y ≤ rate D y :=
    (rate_le_iff hk (rate_pos hd he)).mpr ⟨project D y,hs (project_mem hd y),reconstruct hd y⟩
  rw [project,project,h1.antisymm h2]

omit [MeasurableSpace X] [BorelSpace X] [Nontrivial X] [FiniteDimensional ℝ X] in
theorem common_height (hk : Window K) (hd : Window D) (hs : D ⊆ K)
    {z u : X} (hz : z ∈ D) (hu : ⟪u,z⟫ = ht K u) : ht D u = ht K u :=
  (ht_mono hd.toSolid hk.toSolid hs u).antisymm (hu.symm.trans_le (hd.le _ hz))

/-- The two radial integrals use different domains. On every ray with
endpoint in the indicated open part, the radial endpoints, normal and
Jacobian agree. -/
theorem loss_lower (μ : Measure X) [μ.IsAddHaarMeasure] (hk : Window K) (hl : Window L)
    (hf : f.Nonneg) (hg : g.Nonneg) :
    surface μ K (fun w => (interior L).indicator (f w)) ≤ loss μ f g hk hl := by
  let A := intersection f g hk hl
  have he : A.body = K ∩ L := intersection_body _ _ _ _
  have ha : Window A.body := by rw [he]; exact hk.inter hl
  have hs : A.body ⊆ K := he.subset.trans inter_subset_left
  let N := unitNormals μ hk
  let M := unitNormals μ ha
  let F := fun w => (interior L).indicator (f w)
  let G := fun _ : X => fun x => A.speed x
  have hi : BoundaryInt N F := restricted_integrable N (f.integrable N)
    isOpen_interior.measurableSet
  have hj : BoundaryInt M G := speed_integrable M
  have hh : loss μ f g hk hl = surface μ A.body G :=
    congrArg (fun D => surface μ D G) he.symm
  rw [hh,surface_eq M,surface_eq N]
  change (∫ y in K, liftTest N F y ∂μ) ≤ ∫ y in A.body, liftTest M G y ∂μ
  rw [← integral_indicator hk.compact.measurableSet,← integral_indicator ha.compact.measurableSet]
  refine integral_mono_ae (IntegrableOn.integrable_indicator hi hk.compact.measurableSet)
    (IntegrableOn.integrable_indicator hj ha.compact.measurableSet) ?_
  filter_upwards [N.normal,M.normal,regular_ae M] with y hn hm hr
  have hpos : 0 ≤ A.body.indicator (liftTest M G) y := by
    by_cases hy : y ∈ A.body
    · rw [indicator_of_mem hy]
      exact mul_nonneg (jac_nonneg M y) (intersection_speed_nonneg hk hl hf hg hr)
    rw [indicator_of_notMem hy]
  by_cases hy : y ∈ K
  · rw [indicator_of_mem hy]
    by_cases hh : project K y ∈ interior L
    · have hm' : project K y ∈ A.body := by
        rw [he]
        exact ⟨project_mem hk y,interior_subset hh⟩
      obtain ⟨hy',hp⟩ := common_ray hk ha hs hy hm'
      have hn' := (hn _ (N.unit y)).mpr rfl
      have ht := common_height hk ha hs hm' hn'
      have heq : N.dir y = M.dir y := (hm _ (N.unit y)).mp (by rwa [hp,ht])
      rw [indicator_of_mem hy',liftTest,liftTest,jacobian,jacobian,← heq,ht,hp]
      unfold F G
      rw [indicator_of_mem hh]
      exact mul_le_mul_of_nonneg_left (intersection_le hk hl f g (dir_unit N y) hn')
        (jac_nonneg N y)
    rw [liftTest,show F (N.dir y) (project K y) = 0 from indicator_of_notMem hh _,mul_zero]
    exact hpos
  rw [indicator_of_notMem hy]
  exact hpos

end Test

end Paper
end
