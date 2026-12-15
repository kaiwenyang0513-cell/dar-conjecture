module

public import Paper.Numerical
public import Paper.Brunn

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

/-! ## Corollary 1.1, including the precise notion of sharpness -/

section Numeric
variable {n : ℕ} {x ε D : ℝ}

theorem bound_numeric (hn : 0 < n) (hx : 0 < x) (hx' : x ≤ 1) :
    (2*(1-x^n))^2/(8*(n:ℝ)^2) ≤ (1-x)^2/(2*x) ∧
    (x < 1 → (2*(1-x^n))^2/(8*(n:ℝ)^2) < (1-x)^2/(2*x)) := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hb := one_add_mul_le_pow (show -2 ≤ x-1 by linarith) n
  rw [add_sub_cancel] at hb
  have hm : 1-x^n ≤ (n:ℝ)*(1-x) := by linarith
  have hp : 0 ≤ 1-x^n := sub_nonneg.mpr (pow_le_one₀ hx.le hx')
  have hs : (2*(1-x^n))^2 / (8*(n:ℝ)^2) ≤ (1-x)^2/2 := by
    calc
      _ ≤ (2*((n:ℝ)*(1-x)))^2 / (8*(n:ℝ)^2) := by gcongr
      _ = (1-x)^2/2 := by field_simp; ring
  exact ⟨hs.trans (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)),
    fun h => hs.trans_lt (div_lt_div_of_pos_left (sq_pos_of_pos (sub_pos.mpr h))
      (by positivity) (by linarith))⟩

theorem smallRoot (he : 0 ≤ ε) :
    0 < 1 + ε - Real.sqrt (ε*(2+ε)) ∧ 1 + ε - Real.sqrt (ε*(2+ε)) ≤ 1 ∧
    (1-(1 + ε - Real.sqrt (ε*(2+ε))))^2 / (2*(1 + ε - Real.sqrt (ε*(2+ε)))) = ε := by
  have hs := Real.sq_sqrt (show 0 ≤ ε*(2+ε) by positivity)
  have hr := Real.sqrt_nonneg (ε*(2+ε))
  have hp : 0 < 1 + ε - Real.sqrt (ε*(2+ε)) :=
    sub_pos.mpr ((Real.sqrt_lt' (by linarith)).mpr (by nlinarith))
  refine ⟨hp,?_,(div_eq_iff (by positivity)).mpr ?_⟩ <;> nlinarith

theorem inverse_bound (n : ℕ) (hx : 0 < x) (h : (1-x)^2 / (2*x) ≤ ε) :
    2*(1 - x^n) ≤ Paper.inverse n ε := by
  have he : 0 ≤ ε := le_trans (by positivity) h
  have hp := (smallRoot he).1
  have hs := (div_le_iff₀ (by positivity)).mp h
  have hh : 1 + ε - Real.sqrt (ε*(2+ε)) ≤ x := by
    have hq := Real.sq_sqrt (show 0 ≤ ε*(2+ε) by positivity)
    have hr := Real.sqrt_nonneg (ε*(2+ε))
    by_contra! hlt
    have hm : Real.sqrt (ε*(2+ε)) < 1 + ε - x := by linarith
    nlinarith only [hq,hs,pow_lt_pow_left₀ hm hr (by decide : 2 ≠ 0)]
  unfold Paper.inverse
  gcongr

end Numeric

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem smul_add_sets (a : ℝ) (K L : Set X) : a • (K+L) = a • K + a • L := by
  ext x
  constructor
  · rintro ⟨_,⟨u,hu,v,hv,rfl⟩,rfl⟩
    exact mem_add.mpr ⟨_,smul_mem_smul_set hu,_,smul_mem_smul_set hv,(smul_add a u v).symm⟩
  · rintro ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,rfl⟩
    exact mem_smul_set.mpr ⟨_,add_mem_add hu hv,smul_add a u v⟩

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem image_mix (a b : ℝ) (K L : Set X) :
    Set.image2 (fun x y => a • x + b • y) K L = a • K + b • L := by
  ext x
  constructor
  · rintro ⟨u,hu,v,hv,rfl⟩
    exact add_mem_add (smul_mem_smul_set hu) (smul_mem_smul_set hv)
  · rintro ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨u,hu,v,hv,rfl⟩

theorem dist_eq (μ : Measure X) [μ.IsAddHaarMeasure] (hk : Solid K) (hl : Solid L)
    (hv : μ.real K = 1) (hw : μ.real L = 1) :
    distance μ K L = 2*(1-alignedOverlap μ K L) := by
  have h₁ := (alignment μ hk).compact
  have h₂ := (alignment μ hl).compact
  have hI := (h₁.inter h₂).measurableSet
  have hk' : align μ K \ align μ L = align μ K \ (align μ K ∩ align μ L) := by
    rw [inter_comm,sdiff_inter_self_eq_sdiff]
  rw [distance,measureReal_symmDiff_eq h₁.measurableSet h₂.measurableSet
      h₁.measure_lt_top.ne h₂.measure_lt_top.ne,hk',← sdiff_inter_self_eq_sdiff
      (s := align μ L) (t := align μ K),
    measureReal_sdiff inter_subset_left hI h₁.measure_lt_top.ne,
    measureReal_sdiff inter_subset_right hI h₂.measure_lt_top.ne,
    aligned_volume,aligned_volume,hv,hw,alignedOverlap]
  ring

theorem scaled_volume (μ : Measure X) [μ.IsAddHaarMeasure] (K : Set X)
    {a : ℝ} (ha : 0 ≤ a) : μ.real (a • K) = a^d * μ.real K := by
  simpa only [image_smul] using Brunn.rescale μ K ha

theorem deficit_eq (μ : Measure X) [μ.IsAddHaarMeasure] (hd : d ≠ 0) (K L : Set X) :
    deficit μ d K L = root d (μ.real (K+L))/2-1 := by
  rw [deficit,scaled_volume μ _ (by positivity : (0:ℝ) ≤ 2⁻¹),
    root_mul _ (by positivity) measureReal_nonneg,pow_root hd (by positivity)]
  ring

theorem first_half (μ : Measure X) [μ.IsAddHaarMeasure] (hd : d ≠ 0) (hk : Solid K)
    (hl : Solid L) (hv : μ.real K = 1) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    2*t*deficit μ d K L ≤ deficitAt μ d K L t := by
  rcases ht.eq_or_lt with h|ht
  · rw [← h,deficitAt,sub_zero,one_smul,zero_smul_set hl.ne,add_zero,hv,root,
      Real.one_rpow,sub_self,mul_zero,zero_mul]
  rcases ht'.eq_or_lt with h|ht'
  · rw [h,deficitAt,show (1:ℝ)-1/2 = 2⁻¹ by norm_num,one_div,← smul_add_sets,
      show (2:ℝ)*2⁻¹=1 by norm_num,one_mul]
    exact le_rfl
  let H := ((2:ℝ)⁻¹) • (K+L)
  have h₁ : 0 < 1-2*t := by linarith
  have h₂ : 0 < 2*t := by positivity
  have h := Brunn.compact_bm μ hd h₁ h₂ hk.compact
    (show IsCompact H from (hk.compact.add hl.compact).smul _)
    hk.ne ((hk.ne.add hl.ne).smul_set)
  have hm : (1-2*t) • K + (2*t) • H = (1-t) • K + t • L := by
    unfold H
    rw [← mul_smul,show 2*t*2⁻¹=t by ring,smul_add_sets,← add_assoc,
      ← hk.convex.add_smul h₁.le ht.le,show 1-2*t+t=1-t by ring]
  rw [image_mix,hm,hv,Real.one_rpow] at h
  unfold deficit deficitAt root
  unfold H at h
  linarith

theorem interpolation (μ : Measure X) [μ.IsAddHaarMeasure] (hd : d ≠ 0) (hk : Solid K)
    (hl : Solid L) (hv : μ.real K = 1) (hw : μ.real L = 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    2*min t (1-t)*deficit μ d K L ≤ deficitAt μ d K L t := by
  rcases le_total t (1-t) with h|h
  · rw [min_eq_left h]
    exact first_half μ hd hk hl hv ht (by linarith)
  · have hh := first_half μ hd hl hk hw (t:=1-t) (by linarith) (by linarith)
    rw [deficit,add_comm L K,deficitAt,sub_sub_cancel,add_comm (t • L) ((1-t) • K)] at hh
    rw [min_eq_right h]
    exact hh

theorem stability_of_A (dar_A : TheoremA) : Stability := by
  intro n hn K L hk hl hv hw
  have hd : Module.finrank ℝ (Rn n) ≠ 0 := by rw [finrank_euclideanSpace_fin]; exact hn.ne'
  obtain ⟨hm,hM,_,_,hmain,_⟩ := dar_A n hn K L hk hl
  have hml := (overlap_limits volume hk.1 hl.1 hk.2.2 hl.2.2).2.1
  rw [hv] at hml
  have hm' : alignedOverlap volume K L ≤ 1 := hM.trans hml
  let x := root n (alignedOverlap volume K L)
  let ε := deficit volume n K L
  have hx : 0 < x := root_pos n hm
  have hx' : x ≤ 1 := Real.rpow_le_one hm.le hm' (by positivity)
  have hp : x^n = alignedOverlap volume K L := root_pow hn.ne' hm.le
  have he := dist_eq volume hk.solid hl.solid hv hw
  have hs : sharp n (distance volume K L) = (1-x)^2/(2*x) := by
    rw [sharp,he,show (1:ℝ)-2*(1-alignedOverlap volume K L)/2 = alignedOverlap volume K L by ring]
  have hm₀ : (1-x)^2/(2*x) ≤ ε := by
    have hε := deficit_eq volume hd K L
    rw [finrank_euclideanSpace_fin] at hε
    rw [rhs_expand n (by rw [hv];norm_num) (by rw [hw];norm_num) hm,hv,hw] at hmain
    have hone : root n 1 = 1 := Real.one_rpow _
    rw [hone,one_mul] at hmain
    change x + 1/x ≤ _ at hmain
    unfold ε
    rw [hε]
    calc
      _ = (x+1/x)/2-1 := by field_simp;ring
      _ ≤ _ := by linarith only [hmain]
  have hlow : (distance volume K L)^2/(8*(n:ℝ)^2) ≤ sharp n (distance volume K L) := by
    rw [hs,he,← hp]; exact (bound_numeric hn hx hx').1
  refine ⟨measureReal_nonneg,by rw [he];linarith,hlow,hs.le.trans hm₀,?_,?_,?_⟩
  · intro hD
    have hxlt : x < 1 := hx'.lt_of_ne (by
      intro hh
      rw [he,← hp,hh,one_pow] at hD
      norm_num at hD)
    rw [hs,he,← hp]
    exact (bound_numeric hn hx hx').2 hxlt
  · rw [he,← hp]
    exact inverse_bound n hx hm₀
  · intro t ht ht'
    have hi := interpolation volume hd hk.solid hl.solid hv hw ht ht'
    rw [finrank_euclideanSpace_fin] at hi
    refine ⟨?_,hi⟩
    have hmnn := le_min ht (sub_nonneg.mpr ht')
    calc
      _ = 2 * min t (1-t) * ((distance volume K L)^2/(8*(n:ℝ)^2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hlow.trans (hs.le.trans hm₀)) (by positivity)

end Paper
end
