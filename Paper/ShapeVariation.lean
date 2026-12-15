module

public import Paper.ModeLimit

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

/-! ## The two limits in Section 3 for finitely or compactly many constraints -/

variable {A : CutFamily X ι} {a : X → ℝ} {M C R T : ℝ} {j : ℕ} [Nontrivial X]

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] [Nontrivial X] in
theorem double (hd : Window D) : D ⊆ (2:ℝ) • D := by
  simpa using Laplace.nested hd zero_le_one (by norm_num : (1:ℝ) ≤ 2)

omit [MeasurableSpace X] [BorelSpace X] [Nonempty ι] [CompactSpace ι] in
theorem point_change (hd : Window A.body) (a : X → ℝ) (ht : 0 < T) (x : X) :
    A.point a change T x = A.body.indicator a x - (A.region T).indicator a x := by
  have h₁ : 0 ≤ -A.gap T x ↔ x ∈ A.region T := neg_nonneg
  have he (s : ℝ) (U : Set X) (h : 0 ≤ s ↔ x ∈ U) : a x * step s = U.indicator a x := by
    by_cases hx : x ∈ U
    · rw [step_one (h.mpr hx),mul_one,indicator_of_mem hx]
    rw [step_zero (not_le.mp (mt h.mp hx)),mul_zero,indicator_of_notMem hx]
  rw [point,change,mul_sub,he _ _ (coordinate_nn hd ht x),he _ _ h₁]

theorem Envelope.change_formula (μ : Measure X) [μ.IsAddHaarMeasure] (h : Envelope A M C R)
    (ha : Continuous a) (hT : C ≤ T) :
    (∫ x in (2:ℝ) • A.body, A.point a change T x ∂μ) =
      (∫ x in A.body, a x ∂μ) - ∫ x in A.region T, a x ∂μ := by
  have hK := (h.compact_region hT).measurableSet
  have hi : IntegrableOn a ((2:ℝ) • A.body) μ :=
    ha.continuousOn.integrableOn_compact (h.base.compact.smul _)
  simp_rw [point_change h.base a (h.multiple.trans_le hT)]
  rw [integral_sub (hi.indicator h.base.compact.measurableSet) (hi.indicator hK),
    setIntegral_indicator h.base.compact.measurableSet,setIntegral_indicator hK,
    inter_eq_self_of_subset_right (double h.base),
    inter_eq_self_of_subset_right (h.in_double hT)]

theorem variation (N : Normals μ A.body (ballRef X)) (ha : Continuous a) :
    Tendsto (fun t : ℝ => ((∫ x in A.body, a x ∂μ) -
      (∫ x in A.perturb t, a x ∂μ))/t) (𝓝[>] 0)
      (𝓝 (boundary N (fun _ x => a x*A.speed x))) := by
  obtain ⟨M,C,R,h⟩ := envelope N.base
  have h₁ := (mode_limit N ha change_mode change_value).comp tendsto_inv_nhdsGT_zero
  refine h₁.congr' ?_
  filter_upwards [tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop C)] with t ht
  have hp := h.multiple.trans_le ht
  have he := A.perturb_eq hp
  rw [inv_inv] at he
  rw [Function.comp_apply,h.change_formula μ ha ht,div_eq_inv_mul,he]

omit [MeasurableSpace X] [BorelSpace X] in
theorem point_power (hd : Window A.body) (a : X → ℝ) (ht : 0 < T) (j : ℕ) (x : X) :
    A.point a (power j) T x =
      A.body.indicator (fun y => T^j*((max 0 (A.residual T⁻¹ y))^j*a y)) x := by
  rw [point,power,A.gap_eq ht]
  by_cases hx : x ∈ A.body
  · rw [step_one ((coordinate_nn hd ht x).mpr hx),indicator_of_mem hx,one_mul,
      show max 0 (T * A.residual T⁻¹ x) = T * max 0 (A.residual T⁻¹ x)
        by rw [mul_max_of_nonneg _ _ ht.le,mul_zero],mul_pow]
    ring
  rw [indicator_of_notMem hx,step_zero (not_le.mp (mt (coordinate_nn hd ht x).mp hx)),zero_mul,mul_zero]

theorem power_formula (μ : Measure X) (hd : Window A.body) (a : X → ℝ) (ht : 0 < T) (j : ℕ) :
    (∫ x in (2:ℝ) • A.body, A.point a (power j) T x ∂μ) =
      T^j * ∫ x in A.body, (max 0 (A.residual T⁻¹ x))^j*a x ∂μ := by
  simp_rw [point_power hd a ht j]
  rw [setIntegral_indicator hd.compact.measurableSet,inter_eq_self_of_subset_right (double hd),
    integral_const_mul]

theorem layer (N : Normals μ A.body (ballRef X)) (ha : Continuous a) (hj : 0 < j) :
    Tendsto (fun t : ℝ => ((j:ℝ)+1)/t^(j+1) *
      (∫ x in A.body, (max 0 (A.residual t x))^j*a x ∂μ)) (𝓝[>] 0)
      (𝓝 (boundary N (fun _ x => a x*(max 0 (A.speed x))^(j+1)))) := by
  have h₁ := ((mode_limit N ha (power_mode hj) (power_value hj)).comp
    tendsto_inv_nhdsGT_zero).const_mul ((j:ℝ)+1)
  have he : ((j:ℝ)+1) * boundary N (fun _ x => a x *
      ((max 0 (A.speed x))^(j+1)/((j:ℝ)+1))) =
      boundary N (fun _ x => a x*(max 0 (A.speed x))^(j+1)) := by
    unfold boundary
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    field_simp
  rw [he] at h₁
  refine h₁.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h₀ : 0 < t := ht
  rw [Function.comp_apply,power_formula μ N.base a (inv_pos.mpr h₀),inv_inv,pow_succ,
    div_eq_mul_inv,mul_inv,← inv_pow]
  ring

end CutFamily

end Paper
end
