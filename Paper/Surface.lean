module

public import Paper.Tests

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

/-! ## Boundary area as an integral over cones

An arbitrary measurable normal selection gives the same value. The
position supplied to a test is the actual point of the boundary.
-/

variable {f g : X → X → ℝ}

omit [μ.IsAddHaarMeasure] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem same_normal (N M : Normals μ D (ballRef X)) : N.dir =ᵐ[μ] M.dir := by
  filter_upwards [N.normal,M.normal] with x hx hy
  exact (hy _ (N.unit x)).mp ((hx _ (N.unit x)).mpr rfl)

omit [μ.IsAddHaarMeasure] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem boundary_independent (N M : Normals μ D (ballRef X)) (f : X → X → ℝ) :
    boundary N f = boundary M f := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (same_normal N M)] with x hx
  rw [hx]

theorem Test.integrable [Nontrivial X] (N : Normals μ D (ballRef X)) (F : Test X) :
    BoundaryInt N F.val := by
  obtain ⟨H,hH⟩ := F.bound N.base.compact
  let u : X → Directions X := fun x => ⟨N.dir x,mem_sphere_zero_iff_norm.mpr (dir_unit N x)⟩
  have hu : Measurable u := N.meas.subtype_mk
  have hm : Measurable (fun x => F (N.dir x) (project D x)) :=
    F.cont.measurable.comp (hu.prodMk (measurable_project N.base))
  exact boundary_int_of_bound N hm.aemeasurable
    (C:=H) (Eventually.of_forall fun x => hH _ (dir_unit N x) _ (project_mem N.base x))

omit [μ.IsAddHaarMeasure] in
theorem restricted_integrable (N : Normals μ D (ballRef X))
    (hf : BoundaryInt N f) {O : Set X} (ho : MeasurableSet O) :
    BoundaryInt N (fun w => O.indicator (f w)) := by
  have he : liftTest N (fun w => O.indicator (f w)) =
      (project D ⁻¹' O).indicator (liftTest N f) := by
    ext x
    by_cases hx : project D x ∈ O
    · rw [indicator_of_mem (show x ∈ project D ⁻¹' O from hx),liftTest,indicator_of_mem hx]
      rfl
    rw [indicator_of_notMem (show x ∉ project D ⁻¹' O from hx),liftTest,indicator_of_notMem hx,
      mul_zero]
  rw [BoundaryInt,he]
  exact (show Integrable (liftTest N f) (μ.restrict D) from hf).indicator
    ((measurable_project N.base) ho)

variable [Nontrivial X]

open Classical in
def surface (μ : Measure X) [μ.IsAddHaarMeasure] (D : Set X) (f : X → X → ℝ) :=
  if h : Window D then boundary (unitNormals μ h) f else 0

theorem surface_eq (N : Normals μ D (ballRef X)) (f : X → X → ℝ) :
    surface μ D f = boundary N f := by
  rw [surface,dite_eq_left N.base,boundary_independent _ N]

theorem surface_congr (hd : Window D) (he : ∀ u, ‖u‖ = 1 → ∀ x ∈ D, f u x = g u x) :
    surface μ D f = surface μ D g := by
  let N := unitNormals μ hd
  rw [surface_eq N,surface_eq N]
  exact boundary_congr N (Eventually.of_forall fun x => he _ (dir_unit N x) _ (project_mem hd x))

theorem surface_mono (hd : Window D) (hf : BoundaryInt (unitNormals μ hd) f)
    (hg : BoundaryInt (unitNormals μ hd) g)
    (he : ∀ u, ‖u‖ = 1 → ∀ x ∈ D, f u x ≤ g u x) :
    surface μ D f ≤ surface μ D g := by
  let N := unitNormals μ hd
  rw [surface_eq N,surface_eq N]
  exact boundary_mono N hf hg (Eventually.of_forall fun x =>
    he _ (dir_unit N x) _ (project_mem hd x))

theorem surface_nonneg (hd : Window D)
    (he : ∀ u, ‖u‖ = 1 → ∀ x ∈ D, 0 ≤ f u x) : 0 ≤ surface μ D f := by
  let N := unitNormals μ hd
  rw [surface_eq N]
  exact integral_nonneg fun x => mul_nonneg (jac_nonneg N x)
    (he _ (dir_unit N x) _ (project_mem hd x))

theorem surface_const_mul (μ : Measure X) [μ.IsAddHaarMeasure] (hd : Window D)
    (r : ℝ) (f : X → X → ℝ) :
    surface μ D (fun u x => r * f u x) = r * surface μ D f := by
  let N := unitNormals μ hd
  rw [surface_eq N,surface_eq N,boundary,boundary,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => mul_left_comm _ _ _)

theorem surface_sum {ι : Type*} [Fintype ι] (hd : Window D) (g : ι → X → X → ℝ)
    (hg : ∀ i, BoundaryInt (unitNormals μ hd) (g i)) :
    surface μ D (fun u x => ∑ i, g i u x) = ∑ i, surface μ D (g i) := by
  let N := unitNormals μ hd
  simp only [surface_eq N,boundary,Finset.mul_sum]
  exact integral_finsetSum _ fun i _ => hg i

theorem Test.speed_eq (μ : Measure X) [μ.IsAddHaarMeasure] (F : Test X) (hd : Window D)
    (G : X → X → ℝ → ℝ) :
    surface μ (F.cut hd).body (fun u x => G u x ((F.cut hd).speed x)) =
      surface μ D (fun u x => G u x (F u x)) := by
  let N := unitNormals μ (F.base hd)
  trans surface μ (F.cut hd).body (fun u x => G u x (F u x))
  · rw [surface_eq N,surface_eq N]
    apply boundary_congr
    filter_upwards [regular_ae N] with x hx
    rw [F.speed hd hx]
  rw [F.body]

theorem Test.variation (μ : Measure X) [μ.IsAddHaarMeasure] (F : Test X) (hd : Window D)
    {a : X → ℝ} (ha : Continuous a) :
    Tendsto (fun t : ℝ => ((∫ x in D, a x ∂μ) -
      (∫ x in (F.cut hd).perturb t, a x ∂μ))/t) (𝓝[>] 0)
      (𝓝 (surface μ D (fun u x => a x * F u x))) := by
  let N := unitNormals μ (F.base hd)
  have h := CutFamily.variation N ha
  rw [← surface_eq N,F.speed_eq μ hd (fun _ x r => a x * r),F.body] at h
  exact h

theorem Test.volume_deriv (μ : Measure X) [μ.IsAddHaarMeasure] (F : Test X) (hd : Window D) :
    HasDerivWithinAt (fun t => μ.real ((F.cut hd).perturb t))
      (-surface μ D F.val) (Ici 0) 0 := by
  apply right_deriv
  rw [perturb_zero,F.body]
  simpa only [setIntegral_const,smul_eq_mul,mul_one,one_mul] using
    F.variation μ hd (continuous_const (y:=(1:ℝ)))

end Paper
end
