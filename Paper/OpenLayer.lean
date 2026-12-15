module

public import Paper.Cutoff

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

/-! ## Lower bound on a relatively open part of the boundary

Continuous cutoffs from below give the localized Fatou inequality. -/

variable {A : CutFamily X ι} {O : Set X} {a : X → ℝ} {j : ℕ}

def layerRate (μ : Measure X) (A : CutFamily X ι) (a : X → ℝ) (j : ℕ) (O : Set X) (t : ℝ) :=
  ((j:ℝ)+1)/t^(j+1) * (∫ x in A.body ∩ O, (max 0 (A.residual t x))^j*a x ∂μ)

omit [Nonempty ι] [FiniteDimensional ℝ X] in
theorem layer_mono (μ : Measure X) [μ.IsAddHaarMeasure] (hd : Window A.body)
    (ha : Continuous a) (hp : ∀ x, 0 ≤ a x) (ho : IsOpen O) {χ : X → ℝ}
    (hc : Continuous χ) (hb : ∀ x, χ x ∈ Icc (0:ℝ) 1) (hz : ∀ x, x ∉ O → χ x = 0)
    (j : ℕ) {t : ℝ} (ht : 0 < t) :
    ((j:ℝ)+1)/t^(j+1) * (∫ x in A.body, (max 0 (A.residual t x))^j*(χ x*a x) ∂μ)
      ≤ layerRate μ A a j O t ∧
    layerRate μ A a j O t ≤
      ((j:ℝ)+1)/t^(j+1) * (∫ x in A.body, (max 0 (A.residual t x))^j*a x ∂μ) := by
  let G (x : X) := (max 0 (A.residual t x))^j
  have hg : Continuous G := (continuous_const.max (A.residual_cont t)).pow j
  have hn (x : X) : 0 ≤ G x := pow_nonneg (le_max_left _ _) _
  have hi : IntegrableOn (fun x => G x * a x) A.body μ :=
    (hg.mul ha).continuousOn.integrableOn_compact hd.compact
  have hc' : IntegrableOn (fun x => G x * (χ x*a x)) (A.body ∩ O) μ :=
    ((hg.mul (hc.mul ha)).continuousOn.integrableOn_compact hd.compact).mono_set inter_subset_left
  have he : (∫ x in A.body, G x * (χ x*a x) ∂μ) =
      ∫ x in A.body ∩ O, G x * (χ x*a x) ∂μ := by
    rw [← setIntegral_indicator ho.measurableSet]
    apply integral_congr_ae
    filter_upwards with x
    by_cases h : x ∈ O
    · rw [indicator_of_mem h]
    rw [indicator_of_notMem h,hz x h,zero_mul,mul_zero]
  unfold layerRate
  constructor <;> apply mul_le_mul_of_nonneg_left _ (by positivity)
  · refine he.le.trans (setIntegral_mono_on hc' (hi.mono_set inter_subset_left)
      (hd.compact.measurableSet.inter ho.measurableSet) (fun x _ => ?_))
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hp x) (hb x).2) (hn x)
  exact setIntegral_mono_set hi (Eventually.of_forall fun x => mul_nonneg (hn x) (hp x))
    (Eventually.of_forall fun _ h => h.1)

variable [Nontrivial X]

theorem open_layer (N : Normals μ A.body (ballRef X)) (ho : IsOpen O)
    (ha : Continuous a) (hp : ∀ x, 0 ≤ a x) (hj : 0 < j) :
    boundary N (fun _ => O.indicator (fun x => a x*(max 0 (A.speed x))^(j+1)))
      ≤ liminf (layerRate μ A a j O) (𝓝[>] 0) := by
  obtain ⟨χ,hc,hb,hz,h₁⟩ := cutoffs ho
  have ht := cutoff_limit N (power_integrable N ha (j+1)) hc hb hz h₁
  apply le_of_tendsto' ht
  intro n
  have hm (t : ℝ) := layer_mono μ N.base ha hp ho (hc n) (hb n) (hz n) j (t:=t)
  have h := layer N (hc n |>.mul ha) hj
  simp only [Pi.mul_apply,mul_assoc] at h
  have hfull := layer N ha hj
  rw [← h.liminf_eq]
  refine liminf_le_liminf ?_ h.isBoundedUnder_ge
    (hfull.isBoundedUnder_le.mono_le ?_).isCoboundedUnder_ge
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simpa only [mul_assoc] using (hm (t:=t) ht).1
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hm (t:=t) ht).2

end CutFamily

end Paper
end
