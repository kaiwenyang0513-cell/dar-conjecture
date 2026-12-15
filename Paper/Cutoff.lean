module

public import Paper.BoundaryMeasure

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

/-! ## Continuous cutoffs for a relatively open restriction -/

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [InnerProductSpace ℝ X] in
theorem cutoffs {O : Set X} (ho : IsOpen O) :
    ∃ χ : ℕ → X → ℝ, (∀ n, Continuous (χ n)) ∧ (∀ n x, χ n x ∈ Icc (0:ℝ) 1) ∧
      (∀ n x, x ∉ O → χ n x = 0) ∧ (∀ x ∈ O, ∀ᶠ n in atTop, χ n x = 1) := by
  rcases (Oᶜ).eq_empty_or_nonempty with he|he
  · rw [← compl_compl O,he,compl_empty]
    exact ⟨fun _ _ => 1,fun _ => continuous_const,fun _ _ => ⟨zero_le_one,le_rfl⟩,
      fun _ x hx => (hx (mem_univ x)).elim,fun _ _ => Eventually.of_forall fun _ => rfl⟩
  refine ⟨fun n x => min 1 ((n:ℝ) * infDist x Oᶜ),
    fun _ => continuous_const.min (continuous_const.mul (continuous_infDist_pt _)),
    fun n _ => ⟨le_min zero_le_one (mul_nonneg (Nat.cast_nonneg n) infDist_nonneg),
      min_le_left _ _⟩,?_,?_⟩
  · intro n x hx
    change min 1 ((n:ℝ) * infDist x Oᶜ) = 0
    rw [infDist_zero_of_mem (show x ∈ Oᶜ from hx),mul_zero,min_eq_right zero_le_one]
  intro x hx
  have hp : 0 < infDist x Oᶜ :=
    (ho.isClosed_compl.notMem_iff_infDist_pos he).mp (not_not.mpr hx)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (1 / infDist x Oᶜ))] with n hn
  exact min_eq_left ((div_le_iff₀ hp).mp hn)

variable {O : Set X} {χ : ℕ → X → ℝ} {f : X → X → ℝ}

omit [μ.IsAddHaarMeasure] in
theorem cutoff_limit (N : Normals μ D (ballRef X)) (hf : BoundaryInt N f)
    (hc : ∀ n, Continuous (χ n)) (hb : ∀ n x, χ n x ∈ Icc (0:ℝ) 1)
    (hz : ∀ n x, x ∉ O → χ n x = 0) (ho : ∀ x ∈ O, ∀ᶠ n in atTop, χ n x = 1) :
    Tendsto (fun n => boundary N (fun w x => χ n x * f w x)) atTop
      (𝓝 (boundary N (fun w => O.indicator (f w)))) := by
  let F (n : ℕ) (y : X) := χ n (project D y) * liftTest N f y
  let G (y : X) := jacobian N y * O.indicator (f (N.dir y)) (project D y)
  have hi : Integrable (liftTest N f) (μ.restrict D) := hf
  have ht : Tendsto (fun n => ∫ y in D, F n y ∂μ) atTop (𝓝 (∫ y in D, G y ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun y => ‖liftTest N f y‖)
    · exact fun n => (((hc n).measurable.comp (measurable_project N.base)).aestronglyMeasurable).mul
        hi.aestronglyMeasurable
    · exact hi.norm
    · intro n
      filter_upwards with y
      unfold F
      rw [norm_mul,Real.norm_of_nonneg (hb n _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb n _).2
    filter_upwards with y
    apply EventuallyEq.tendsto
    by_cases h : project D y ∈ O
    · filter_upwards [ho _ h] with n hn
      simp only [F,G,hn,one_mul,indicator_of_mem h,liftTest]
    exact Eventually.of_forall fun n => by
      simp only [F,G,hz n _ h,zero_mul,indicator_of_notMem h,mul_zero]
  refine ht.congr fun n => ?_
  apply integral_congr_ae
  filter_upwards with y
  exact mul_left_comm _ _ _

omit [μ.IsAddHaarMeasure] [BorelSpace X] [MeasurableSpace X] [FiniteDimensional ℝ X]
  [Nonempty ι] in
theorem residual_cont (A : CutFamily X ι) (t : ℝ) : Continuous (A.residual t) := by
  apply isCompact_univ.continuous_sSup (f:=fun x i => ⟪A.u i,x⟫ - A.b i + t*A.F i x)
  exact (((A.normal_cont.comp continuous_snd).inner continuous_fst).sub
    (A.height_cont.comp continuous_snd)).add (continuous_const.mul (A.test_cont.comp continuous_swap))

end CutFamily

end Paper
end
