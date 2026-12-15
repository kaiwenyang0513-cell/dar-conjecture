module

public import Paper.Modes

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

/-! ## Truncation of the two-sided variation to a fixed shell -/

variable {A : CutFamily X ι} {M C R T s B H : ℝ} {a : X → ℝ} {Φ : ℝ → ℝ → ℝ}

def coordinate (D : Set X) (T : ℝ) (x : X) := T * (1 - rate D x ^ d)

def point (A : CutFamily X ι) (a : X → ℝ) (Φ : ℝ → ℝ → ℝ) (T : ℝ) (y : X) :=
  a y * Φ (coordinate A.body T y) (A.gap T y)

def rayFn (A : CutFamily X ι) (a : X → ℝ) (Φ : ℝ → ℝ → ℝ) (T : ℝ) (x : X) (s : ℝ) :=
  let y := inward d T s • project A.body x
  a y * Φ s (A.gap T y)

variable [Nontrivial X]

section positions
omit [MeasurableSpace X] [BorelSpace X]

theorem coordinate_nn (hd : Window D) (hT : 0 < T) (y : X) :
    0 ≤ coordinate D T y ↔ y ∈ D := by
  rw [coordinate,mul_nonneg_iff_of_pos_left hT,sub_nonneg,← rate_iff hd]
  have hn : d ≠ 0 := Module.finrank_pos.ne'
  simpa only [one_pow] using pow_le_pow_iff_left₀ (rate_nonneg hd y) zero_le_one hn

theorem coordinate_at (hd : Window D) (hT : 0 < T) (hs : s ≤ T) {x : X} (hx : x ≠ 0) :
    coordinate D T (inward d T s • project D x) = s := by
  rw [coordinate,rate_hom hd (inward_nonneg d hT hs),project_unit hd hx,mul_one,
    inward_pow Module.finrank_pos.ne' hT hs,sub_sub_cancel,mul_div_cancel₀ _ hT.ne']

theorem inward_double (hd : Window D) (x : X) (hT : 0 < T) (hs : s ∈ band d T) :
    inward d T s • project D x ∈ (2:ℝ) • D := by
  have h := inward_nonneg d hT hs.2
  have h₁ : inward d T s ≤ 2 := by
    rw [← pow_le_pow_iff_left₀ h (by norm_num) (show d ≠ 0 from Module.finrank_pos.ne'),
      inward_pow Module.finrank_pos.ne' hT hs.2]
    have h₂ : 1-2^d ≤ s/T := (le_div_iff₀ hT).mpr hs.1.le
    linarith
  exact Laplace.nested hd h h₁ (smul_mem_smul_set (project_mem hd x))

theorem Envelope.off (h : Envelope A M C R) (hT : C ≤ T) (hm : Mode Φ) (x : X)
    (hx : coordinate A.body T x ∉ Ioc (-(2*R)) (2*R)) :
    Φ (coordinate A.body T x) (A.gap T x) = 0 := by
  have ht := h.multiple.trans_le hT
  have hr := h.length
  have h₀ := sub_nonneg.mpr ((div_le_one ht).mpr hT)
  have h₁ := div_nonneg h.multiple.le ht.le
  have hn : d ≠ 0 := Module.finrank_pos.ne'
  obtain ⟨hb,hb'⟩ := h.bounds hT
  rcases le_or_gt 0 (coordinate A.body T x) with hz|hz
  · apply hm.inside _ _ hz
    have hz' : 2*R < coordinate A.body T x :=
      not_le.mp (fun he => hx ⟨by linarith,he⟩)
    have hpow : rate A.body x ^ d ≤ (1-C/T)^d := by
      apply le_trans _ hb
      have hhe : 2*R/T < 1-rate A.body x ^ d := (div_lt_iff₀' ht).mpr hz'
      linarith only [hhe,show 0 < R/T by positivity,show 2*R/T=2*(R/T) by ring]
    have hh := (pow_le_pow_iff_left₀ (rate_nonneg h.base x) h₀ hn).mp hpow
    rcases h₀.eq_or_lt with he|he
    · have hx0 : x = 0 := by
        by_contra hne
        exact not_lt_of_ge (hh.trans_eq he.symm) (rate_pos h.base hne)
      apply (h.shell hT).1
      rw [hx0,← he,zero_smul_set h.base.ne]
      rfl
    exact (h.shell hT).1 ((rate_le_iff h.base he).mp hh)
  apply hm.out _ _ hz
  by_contra! hneg
  have hl := (h.shell hT).2 (show x ∈ A.region T from hneg)
  have hh := (rate_le_iff h.base (show 0 < 1+C/T by positivity)).mpr hl
  have hpow := (pow_le_pow_left₀ (rate_nonneg h.base x) hh d).trans hb'
  have h₃ : -(2*R) < coordinate A.body T x := by
    rw [coordinate,← div_lt_iff₀' ht]
    linarith only [hpow,show 0 < R/T by positivity,show -(2*R)/T= -2*(R/T) by ring]
  exact hx ⟨h₃,hz.le.trans (by positivity)⟩

theorem Envelope.ray_bound (h : Envelope A M C R) (hT : 2*R ≤ T)
    (hb : ∀ z w, (0 ≤ z → w ≤ M) → ‖Φ z w‖ ≤ B)
    (ha : ∀ y ∈ (2:ℝ) • A.body, ‖a y‖ ≤ H) (x : X) :
    ∀ᵐ s ∂volume.restrict (Ioc (-(2*R)) (2*R)), ‖A.rayFn a Φ T x s‖ ≤ H*B := by
  have hr := h.length
  have ht := (show 0 < 2*R by positivity).trans_le hT
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have h₁ := ha _ (inward_double h.base x ht (band_large (X:=X) (by positivity) hT hs))
  rw [rayFn,norm_mul]
  refine mul_le_mul h₁ (hb _ _ (fun hs' => ?_)) (norm_nonneg _) ((norm_nonneg _).trans h₁)
  apply h.gap_bounded ht.le
  exact h.base.convex.smul_mem_of_zero_mem (interior_subset h.base.zero)
    (project_mem h.base x) ⟨inward_nonneg d ht (hs.2.trans hT),
    inward_le d ht hs' (hs.2.trans hT)⟩

end positions

omit [Nontrivial X] [Nonempty ι] in
theorem point_meas (hd : Window A.body) (ha : Measurable a) (hm : Mode Φ) (T : ℝ) :
    Measurable (A.point a Φ T) := by
  have hc : Measurable (coordinate A.body T) :=
    measurable_const.mul (measurable_const.sub ((rate_continuous hd).measurable.pow_const _))
  exact ha.mul (hm.meas.comp (hc.prodMk (A.gap_cont T).measurable))

omit [Nontrivial X] [Nonempty ι] in
theorem ray_meas (hd : Window A.body) (ha : Measurable a) (hm : Mode Φ) (T : ℝ) :
    Measurable (Function.uncurry (A.rayFn a Φ T)) := by
  have hy : Measurable (fun p : X × ℝ => inward d T p.2 • project A.body p.1) := by
    apply Measurable.smul _ ((measurable_project hd).comp measurable_fst)
    unfold inward
    fun_prop
  exact (ha.comp hy).mul (hm.meas.comp (measurable_snd.prodMk ((A.gap_cont T).measurable.comp hy)))

theorem Envelope.formula (μ : Measure X) [μ.IsAddHaarMeasure] (h : Envelope A M C R)
    (hT : C ≤ T) (hT' : 2*R ≤ T) (ha : Measurable a)
    (hh : ∀ y ∈ (2:ℝ) • A.body, ‖a y‖ ≤ H) (hm : Mode Φ) :
    T * (∫ y in (2:ℝ) • A.body, A.point a Φ T y ∂μ) =
      ∫ x in A.body, (∫ s in Ioc (-(2*R)) (2*R), A.rayFn a Φ T x s) ∂μ := by
  have ht := h.multiple.trans_le hT
  have hr := h.length
  have hi := band_large (X:=X) (by positivity) hT'
  obtain ⟨B,_,hb⟩ := hm.bounded M h.positive
  have hbd : ∀ y ∈ (2:ℝ) • A.body, ‖A.point a Φ T y‖ ≤ H*B := by
    intro y hy
    rw [point,norm_mul]
    exact mul_le_mul (hh _ hy) (hb _ _ (fun h' => h.gap_bounded ht.le
      ((coordinate_nn h.base ht _).mp h'))) (norm_nonneg _) ((norm_nonneg _).trans (hh _ hy))
  rw [annulus μ h.base ht (point_meas h.base ha hm T) hbd]
  apply integral_congr_ae
  have hx' : ∀ᵐ x ∂μ, x ≠ 0 := measure_eq_zero_iff_ae_notMem.mp (measure_singleton _)
  filter_upwards [ae_restrict_of_ae hx'] with x hx
  have hz : ∀ s ∈ band d T \ Ioc (-(2*R)) (2*R),
      A.point a Φ T (inward d T s • project A.body x) = 0 := by
    intro s hs
    unfold point
    apply mul_eq_zero_of_right
    apply h.off hT hm
    rw [coordinate_at h.base ht hs.1.2 hx]
    exact hs.2
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (show MeasurableSet (band d T) from measurableSet_Ioc) hi hz]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  dsimp only [point,rayFn]
  rw [coordinate_at h.base ht (hs.2.trans hT') hx]

end CutFamily

end Paper
end
