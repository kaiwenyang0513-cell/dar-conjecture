module

public import Paper.OptimizedVariation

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

open ConvexVol.Radial Metric
namespace CutFamily
variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι] [Nonempty ι]

/-! ## The surface integral in radial coordinates -/

def jacobian (N : Normals μ D (ballRef X)) (x : X) : ℝ := (d:ℝ) / ht D (N.dir x)

def liftTest (N : Normals μ D (ballRef X)) (f : X → X → ℝ) (x : X) :=
  jacobian N x * f (N.dir x) (project D x)

def BoundaryInt (N : Normals μ D (ballRef X)) (f : X → X → ℝ) :=
  IntegrableOn (liftTest N f) D μ

omit [μ.IsAddHaarMeasure] [BorelSpace X] in
theorem dir_unit (N : Normals μ D (ballRef X)) (x : X) : ‖N.dir x‖ = 1 :=
  (ball_height _).symm.trans (N.unit x)

omit [μ.IsAddHaarMeasure] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem jac_nonneg (N : Normals μ D (ballRef X)) (x : X) : 0 ≤ jacobian N x :=
  div_nonneg (Nat.cast_nonneg _) (ht_nonneg N.base _)

omit [μ.IsAddHaarMeasure] [FiniteDimensional ℝ X] in
theorem jac_meas (N : Normals μ D (ballRef X)) : Measurable (jacobian N) :=
  measurable_const.div (N.base.continuous.measurable.comp N.meas)

omit [μ.IsAddHaarMeasure] [BorelSpace X] in
theorem jac_bound (N : Normals μ D (ballRef X)) :
    ∃ H : ℝ, ∀ x, ‖jacobian N x‖ ≤ H := by
  have hc : ContinuousOn (fun u : X => (d:ℝ)/ht D u) (sphere (0:X) 1) := by
    refine continuousOn_const.div N.base.continuous.continuousOn (fun u hu => ?_)
    have he : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    exact (ht_pos N.base (norm_pos_iff.mp (zero_lt_one.trans_eq he.symm))).ne'
  obtain ⟨H,hH⟩ := (isCompact_sphere _ _).exists_bound_of_continuousOn hc
  exact ⟨H,fun x => hH _ (mem_sphere_zero_iff_norm.mpr (dir_unit N x))⟩

theorem boundary_int_of_bound (N : Normals μ D (ballRef X)) {f : X → X → ℝ} {C : ℝ}
    (hm : AEMeasurable (fun x => f (N.dir x) (project D x)) μ)
    (hb : ∀ᵐ x ∂μ, ‖f (N.dir x) (project D x)‖ ≤ C) :
    BoundaryInt N f := by
  obtain ⟨H,hH⟩ := jac_bound N
  let := isFiniteMeasure_restrict.mpr (N.base.compact.measure_lt_top (μ:=μ)).ne
  have he : AEMeasurable (liftTest N f) μ := (jac_meas N).aemeasurable.mul hm
  refine Integrable.of_bound he.restrict.aestronglyMeasurable (H*C) ?_
  filter_upwards [ae_restrict_of_ae hb] with x hx
  rw [liftTest,norm_mul]
  exact mul_le_mul (hH _) hx (norm_nonneg _) ((norm_nonneg _).trans (hH x))

omit [μ.IsAddHaarMeasure] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem boundary_congr (N : Normals μ D (ballRef X)) {f g : X → X → ℝ}
    (he : ∀ᵐ x ∂μ, f (N.dir x) (project D x) = g (N.dir x) (project D x)) :
    boundary N f = boundary N g := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae he] with x hx
  rw [hx]

omit [μ.IsAddHaarMeasure] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem boundary_mono (N : Normals μ D (ballRef X)) {f g : X → X → ℝ}
    (hf : BoundaryInt N f) (hg : BoundaryInt N g)
    (he : ∀ᵐ x ∂μ, f (N.dir x) (project D x) ≤ g (N.dir x) (project D x)) :
    boundary N f ≤ boundary N g := by
  refine integral_mono_ae hf hg ?_
  filter_upwards [ae_restrict_of_ae he] with x hx
  exact mul_le_mul_of_nonneg_left hx (jac_nonneg N x)

variable {A : CutFamily X ι} [Nontrivial X]

omit [μ.IsAddHaarMeasure] in
theorem speed_meas (N : Normals μ A.body (ballRef X)) :
    AEMeasurable (fun y => A.speed (project A.body y)) μ := by
  refine aemeasurable_of_tendsto_metrizable_ae' (f:=fun n : ℕ => fun y =>
    A.gap n (project A.body y)) (fun n =>
      ((A.gap_cont n).measurable.comp (measurable_project N.base)).aemeasurable) ?_
  filter_upwards [regular_ae N] with x hx
  simpa only [zero_div,sub_zero,one_smul,zero_mul] using
    hx.ray_limit N.base (tendsto_natCast_atTop_atTop (R:=ℝ))
      (tendsto_const_nhds (x:=(0:ℝ)))

omit [μ.IsAddHaarMeasure] [BorelSpace X] in
theorem speed_bound (N : Normals μ A.body (ballRef X)) :
    ∃ M : ℝ, ∀ᵐ x ∂μ, |A.speed (project A.body x)| ≤ M := by
  obtain ⟨M,C,R,h⟩ := envelope N.base
  refine ⟨M,?_⟩
  filter_upwards [regular_ae N] with x hx
  obtain ⟨i,_,he⟩ := hx.maximizer N.base
  rw [he]
  exact abs_le.mpr ⟨h.lower i _,h.upper i _ hx.1⟩

theorem speed_integrable (N : Normals μ A.body (ballRef X)) :
    BoundaryInt N (fun _ x => A.speed x) := by
  obtain ⟨M,hM⟩ := speed_bound N
  refine boundary_int_of_bound N (speed_meas N) (C:=M) ?_
  simpa only [Real.norm_eq_abs] using hM

theorem power_integrable (N : Normals μ A.body (ballRef X)) {a : X → ℝ} (ha : Continuous a) (j : ℕ) :
    BoundaryInt N (fun _ x => a x * (max 0 (A.speed x))^j) := by
  obtain ⟨H,hH⟩ := N.base.compact.exists_bound_of_continuousOn ha.continuousOn
  obtain ⟨M,hM⟩ := speed_bound N
  refine boundary_int_of_bound N
    ((ha.measurable.comp (measurable_project N.base)).aemeasurable.mul
      ((aemeasurable_const.max (speed_meas N)).pow_const j)) (C:=H*M^j) ?_
  filter_upwards [hM] with x hx
  rw [norm_mul,norm_pow]
  have hl := hH _ (project_mem N.base x)
  refine mul_le_mul hl (pow_le_pow_left₀ (norm_nonneg _) ?_ _) (by positivity)
    ((norm_nonneg _).trans hl)
  rw [Real.norm_of_nonneg (le_max_left _ _)]
  exact max_le ((abs_nonneg _).trans hx) ((le_abs_self _).trans hx)

end CutFamily

end Paper
end
