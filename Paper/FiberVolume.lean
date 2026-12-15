module

public import Paper.Vertical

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

open WithLp
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
local notation "mY" => Module.finrank ℝ Y

namespace Frame
variable {F : Frame X Y} {e : X}

/-! ## Cavalieri's formula with the exact normalization -/

def coordinates (he : F.Normal e) (hr : mY+1 = d) : (Y × ℝ) ≃ᵐ X :=
  (MeasurableEquiv.toLp 2 _).trans (chart he hr).toHomeomorph.toMeasurableEquiv

theorem Normal.preserving (he : F.Normal e) (hr : mY+1 = d) :
    MeasurePreserving (coordinates he hr) volume volume :=
  (chart he hr).measurePreserving.comp (WithLp.volume_preserving_toLp _ _)

theorem Normal.fubini (he : F.Normal e) (hr : mY+1 = d) {f : X → ℝ}
    (hi : Integrable f volume) :
    Integrable (fun y => ∫ s, f (F.join e y s)) volume ∧
      (∫ x, f x) = ∫ y, ∫ s, f (F.join e y s) := by
  let g := coordinates he hr
  have hp := he.preserving hr
  have hj : Integrable (f ∘ g) ((volume : Measure Y).prod volume) :=
    (hp.integrable_comp_emb g.measurableEmbedding).mpr hi
  refine ⟨hj.integral_prod_left,?_⟩
  rw [← hp.integral_comp']
  exact integral_prod (f ∘ g) hj

variable {a : Y → ℝ}

theorem Normal.weight (he : F.Normal e) (hr : mY+1 = d) (hc : IsCompact D) (ha : Continuous a) :
    Integrable (fun y => volume.real (F.fiber e D y) * a y) volume ∧
      (∫ x in D, a (F.proj x)) = ∫ y, volume.real (F.fiber e D y) * a y := by
  let f (x : X) := a (F.proj x)
  have hi : IntegrableOn f D volume :=
    (ha.comp F.proj.continuous_of_finiteDimensional).continuousOn.integrableOn_compact hc
  have h := he.fubini hr (hi.integrable_indicator hc.measurableSet)
  have he' (y : Y) :
      (∫ s, D.indicator f (F.join e y s)) = volume.real (F.fiber e D y) * a y := by
    have hh : (fun s => D.indicator f (F.join e y s)) =
        (F.fiber e D y).indicator (fun _ => a y) := by
      ext s
      by_cases h : F.join e y s ∈ D
      · rw [indicator_of_mem h,indicator_of_mem (show s ∈ F.fiber e D y from h)]
        unfold f
        rw [he.first]
      rw [indicator_of_notMem h,indicator_of_notMem (show s ∉ F.fiber e D y from h)]
    rw [hh,integral_indicator (he.compact hc y).measurableSet,setIntegral_const,smul_eq_mul]
  simp_rw [he',integral_indicator hc.measurableSet] at h
  exact h

def slab (F : Frame X Y) (e : X) (D : Set X) (a : Y → ℝ) (t : ℝ) (y : Y) :=
  min t (volume.real (F.fiber e D y)) / t * a y

theorem Normal.difference (he : F.Normal e) (hr : mY+1 = d) (hd : Window D) (ha : Continuous a)
    {t : ℝ} (ht : 0 < t) :
    Integrable (F.slab e D a t) volume ∧
      ((∫ x in D, a (F.proj x)) - ∫ x in trimmed D e t, a (F.proj x))/t =
        ∫ y, F.slab e D a t y := by
  obtain ⟨hi,h₁⟩ := he.weight hr hd.compact ha
  obtain ⟨hj,h₂⟩ := he.weight hr (compact_trimmed hd.compact e t) ha
  have he' : F.slab e D a t = fun y => (volume.real (F.fiber e D y)*a y -
      volume.real (F.fiber e (trimmed D e t) y)*a y) / t := by
    funext y
    rw [slab,← he.slab_length hd.compact hd.convex y ht.le,← sub_mul,div_mul_eq_mul_div]
  rw [he',h₁,h₂,integral_div,integral_sub hi hj]
  exact ⟨(hi.sub hj).div_const t,rfl⟩

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem Normal.dominated (he : F.Normal e) (D : Set X) (a : Y → ℝ)
    {t : ℝ} (ht : 0 < t) (y : Y) :
    ‖F.slab e D a t y‖ ≤ (F.proj '' D).indicator (fun z => ‖a z‖) y := by
  rw [slab]
  by_cases hy : y ∈ F.proj '' D
  · rw [indicator_of_mem hy,norm_mul,
      Real.norm_of_nonneg (div_nonneg (le_min ht.le measureReal_nonneg) ht.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one ht).mpr (min_le_left _ _))
  rw [indicator_of_notMem hy,he.empty hy,measureReal_empty,min_eq_right ht.le,
    zero_div,zero_mul,norm_zero]

theorem Normal.slab_limit (he : F.Normal e) (hr : mY+1 = d) (hd : Window D) (ha : Continuous a) :
    Tendsto (fun t => ((∫ x in D, a (F.proj x)) -
      ∫ x in trimmed D e t, a (F.proj x))/t) (𝓝[>] 0)
      (𝓝 (∫ y in F.proj '' D, a y)) := by
  have hp := F.window hd
  refine Tendsto.congr' (f₁:=fun t => ∫ y, F.slab e D a t y)
    (Eventually.mono self_mem_nhdsWithin (fun _ ht => (he.difference hr hd ha ht).2.symm)) ?_
  rw [← integral_indicator hp.compact.measurableSet]
  apply tendsto_integral_filter_of_dominated_convergence
    ((F.proj '' D).indicator (fun y => ‖a y‖))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (he.difference hr hd ha ht).1.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact Eventually.of_forall (he.dominated D a ht)
  · exact (ha.norm.continuousOn.integrableOn_compact hp.compact).integrable_indicator
      hp.compact.measurableSet
  have hm : ∀ᵐ y ∂volume, y ∉ frontier (F.proj '' D) :=
    measure_eq_zero_iff_ae_notMem.mp (hp.convex.addHaar_frontier volume)
  filter_upwards [hm] with y hy
  apply EventuallyEq.tendsto
  by_cases h : y ∈ F.proj '' D
  · have hi : y ∈ interior (F.proj '' D) := by_contra (fun hh => hy ⟨subset_closure h,hh⟩)
    filter_upwards [Ioo_mem_nhdsGT (he.fiber_pos hr hd hi)] with t ht
    rw [slab,min_eq_left ht.2.le,div_self ht.1.ne',one_mul,indicator_of_mem h]
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [slab,he.empty h,measureReal_empty,min_eq_right (le_of_lt ht),zero_div,zero_mul,
    indicator_of_notMem h]

end Frame

end Paper
end
