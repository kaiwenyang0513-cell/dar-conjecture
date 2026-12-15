module

public import Paper.Reverse

@[expose] public section

section PartPolar

/-! A compact section of the normal rays, and the radial projection.
All directions are parametrized by unit support height. -/
open Set Topology Metric
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace ConvexVol
namespace Radial
open Caps Tilt SupportSets

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {D H C : Set X} {x w : X} {a : ℝ}

def sectionOf (D : Set X) : Set X := {v | ht D v = 1}
def normalized (D : Set X) (x : X) := (ht D x)⁻¹ • x
def rate (D : Set X) := ht (sectionOf D)
def project (D : Set X) (x : X) := (rate D x)⁻¹ • x

theorem ht_zero (hD : Solid D) : ht D 0 = 0 := by
  obtain ⟨x,_,he⟩ := hD.attains 0
  rw [← he,inner_zero_left]

theorem ht_lower (hD : Window D) : ∃ r : ℝ, 0 < r ∧ ∀ w, r * ‖w‖ ≤ ht D w := by
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp hD.zero)
  refine ⟨r,hr,fun w => ?_⟩
  by_cases hw : w = 0
  · simp only [hw,norm_zero,mul_zero,ht_zero hD.toSolid,le_refl]
  have hp := norm_pos_iff.mpr hw
  let z := (r/‖w‖) • w
  have hz : z ∈ closedBall (0 : X) r := by
    rw [mem_closedBall,dist_zero_right]
    unfold z
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hr hp),div_mul_cancel₀ _ hp.ne']
  have he : ⟪w,z⟫ = r * ‖w‖ := by
    unfold z
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp
  exact he.ge.trans (hD.le _ (hb hz))

theorem ht_pos (hD : Window D) (hw : w ≠ 0) : 0 < ht D w := by
  obtain ⟨r,hr,h⟩ := ht_lower hD
  exact (mul_pos hr (norm_pos_iff.mpr hw)).trans_le (h w)

theorem ht_nonneg (hD : Window D) (w : X) : 0 ≤ ht D w := by
  simpa only [inner_zero_right] using hD.le w (interior_subset hD.zero)

theorem section_ne_zero (hD : Window D) (hw : w ∈ sectionOf D) : w ≠ 0 := by
  intro he
  exact one_ne_zero ((show ht D w = 1 from hw).symm.trans (by rw [he,ht_zero hD.toSolid]))

theorem normal_mem (hD : Window D) (hw : w ≠ 0) : normalized D w ∈ sectionOf D := by
  have hp := ht_pos hD hw
  change ht D ((ht D w)⁻¹ • w) = 1
  rw [hD.hom (inv_pos.mpr hp).le,inv_mul_cancel₀ hp.ne']

theorem ht_mono (hD : Solid D) (hH : Solid H) (hs : D ⊆ H) (w : X) : ht D w ≤ ht H w := by
  obtain ⟨x,hx,he⟩ := hD.attains w
  exact he.ge.trans (hH.le _ (hs hx))

theorem normal_smul (hD : Window D) (ha : 0 < a) (w : X) :
    normalized D (a • w) = normalized D w := by
  unfold normalized
  rw [hD.hom ha.le,mul_inv,smul_smul,mul_assoc,mul_left_comm,inv_mul_cancel₀ ha.ne',mul_one]

variable [FiniteDimensional ℝ X]

theorem compact_section (hD : Window D) : IsCompact (sectionOf D) := by
  refine isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_eq hD.continuous continuous_const,(isBounded_iff_subset_closedBall 0).mpr ?_⟩
  obtain ⟨r,hr,hh⟩ := ht_lower hD
  refine ⟨1/r,fun w hw => ?_⟩
  rw [mem_closedBall,dist_zero_right,le_div_iff₀ hr,mul_comm]
  exact (hh w).trans_eq hw

theorem test (hD : Window D) (hH : Solid H) :
    x ∈ H ↔ ∀ w ∈ sectionOf D, ⟪w,x⟫ ≤ ht H w := by
  refine ⟨fun hx w _ => hH.le w hx,fun h => ?_⟩
  rw [(represents_solid hH).eq_window]
  intro w
  by_cases hw : w = 0
  · rw [hw,inner_zero_left,ht_zero hH]
  have hp := ht_pos hD hw
  have he := h _ (normal_mem hD hw)
  unfold normalized at he
  rw [real_inner_smul_left,hH.hom (inv_pos.mpr hp).le] at he
  exact le_of_mul_le_mul_left he (inv_pos.mpr hp)

theorem rate_continuous (hD : Window D) : Continuous (rate D) :=
  (compact_section hD).continuous_sSup (f := fun x w => ⟪x,w⟫)
    (continuous_fst.inner continuous_snd)

theorem rate_le (hD : Window D) (hw : w ∈ sectionOf D) (x : X) : ⟪w,x⟫ ≤ rate D x := by
  rw [real_inner_comm]
  exact le_csSup ((compact_section hD).bddAbove_image
    (continuous_const.inner continuous_id).continuousOn) (mem_image_of_mem _ hw)

theorem rate_pos (hD : Window D) (hx : x ≠ 0) : 0 < rate D x := by
  refine lt_of_lt_of_le ?_ (rate_le hD (normal_mem hD hx) x)
  unfold normalized
  rw [real_inner_smul_left]
  exact mul_pos (inv_pos.mpr (ht_pos hD hx)) (real_inner_self_pos.mpr hx)

variable [Nontrivial X]

omit [FiniteDimensional ℝ X] in
theorem section_ne (hD : Window D) : (sectionOf D).Nonempty := by
  obtain ⟨v,hv⟩ := exists_ne (0 : X)
  exact ⟨_,normal_mem hD hv⟩

theorem reaches (hD : Window D) (x : X) : ∃ w ∈ sectionOf D, ⟪w,x⟫ = rate D x := by
  obtain ⟨w,hw,hm⟩ := (compact_section hD).exists_isMaxOn (section_ne hD)
    (show Continuous (fun w => ⟪x,w⟫) by fun_prop).continuousOn
  refine ⟨w,hw,le_antisymm (rate_le hD hw x) ?_⟩
  rw [real_inner_comm]
  apply csSup_le ((section_ne hD).image _)
  rintro _ ⟨v,hv,rfl⟩
  exact hm hv

theorem rate_zero (hD : Window D) : rate D 0 = 0 := by
  obtain ⟨w,_,he⟩ := reaches hD 0
  rw [← he,inner_zero_right]

theorem rate_nonneg (hD : Window D) (x : X) : 0 ≤ rate D x := by
  by_cases hx : x = 0
  · rw [hx,rate_zero hD]
  exact (rate_pos hD hx).le

theorem rate_hom (hD : Window D) (ha : 0 ≤ a) (x : X) : rate D (a • x) = a * rate D x := by
  obtain ⟨v,hv,he⟩ := reaches hD x
  obtain ⟨w,hw,he'⟩ := reaches hD (a • x)
  refine le_antisymm ?_ ?_
  · rw [← he',real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left (rate_le hD hw x) ha
  · rw [← he,← real_inner_smul_right]
    exact rate_le hD hv _

theorem rate_iff (hD : Window D) : rate D x ≤ 1 ↔ x ∈ D := by
  rw [test hD hD.toSolid]
  constructor
  · intro h w hw
    exact (rate_le hD hw x).trans (h.trans_eq (show ht D w = 1 from hw).symm)
  · intro h
    obtain ⟨w,hw,he⟩ := reaches hD x
    exact he.ge.trans ((h w hw).trans_eq hw)

theorem project_unit (hD : Window D) (hx : x ≠ 0) : rate D (project D x) = 1 := by
  have hp := rate_pos hD hx
  unfold project
  rw [rate_hom hD (inv_pos.mpr hp).le,inv_mul_cancel₀ hp.ne']

omit [Nontrivial X] in
theorem reconstruct (hD : Window D) (x : X) : rate D x • project D x = x := by
  by_cases hx : x = 0
  · simp [project,hx]
  exact smul_inv_smul₀ (rate_pos hD hx).ne' _

theorem project_mem (hD : Window D) (x : X) : project D x ∈ D := by
  by_cases hx : x = 0
  · simpa only [hx,project,smul_zero] using interior_subset hD.zero
  exact (rate_iff hD).mp (project_unit hD hx).le

theorem project_smul (hD : Window D) (ha : 0 < a) (x : X) :
    project D (a • x) = project D x := by
  unfold project
  rw [rate_hom hD ha.le,mul_inv,smul_smul,mul_assoc,mul_left_comm,inv_mul_cancel₀ ha.ne',mul_one]

theorem rate_le_iff (hD : Window D) (ha : 0 < a) : rate D x ≤ a ↔ x ∈ a • D := by
  rw [mem_smul_set_iff_inv_smul_mem₀ ha.ne',← rate_iff hD,rate_hom hD (inv_pos.mpr ha).le,
    inv_mul_le_iff₀ ha,mul_one]

end Radial
end ConvexVol
end

end PartPolar
open MeasureTheory Set Filter Topology
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace ConvexVol
namespace Radial
open Caps Tilt SupportSets

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {C D H K L : Set X} {f g : X → ℝ} {x w : X} {T a : ℝ}
theorem height_sum (hk : Solid K) (hl : Solid L) (w : X) :
    ht (K+L) w = ht K w + ht L w :=
  congrFun ((represents_solid hk).sum (represents_solid hl)).height w

end Radial
end ConvexVol
end
section PartSectors

/-! The radial volume coordinate is uniform and independent of the
intersection of the ray with the boundary. -/
open MeasureTheory Set
open scoped ENNReal Pointwise RealInnerProductSpace
noncomputable section
namespace ConvexVol
namespace Radial
open Caps Tilt

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [Nontrivial X] {D U : Set X} {s t : ℝ}
local notation "n" => Module.finrank ℝ X

def sector (D U : Set X) := D ∩ project D ⁻¹' U

theorem sector_scale (hD : Window D) (U : Set X) (ht : 0 < t) (ht' : t ≤ 1) :
    {x | rate D x ^ n ≤ t} ∩ sector D U = (t^((n:ℝ)⁻¹)) • sector D U := by
  let r := t^((n:ℝ)⁻¹)
  have hn : n ≠ 0 := Module.finrank_pos.ne'
  have hr : 0 < r := Real.rpow_pos_of_pos ht _
  have hr' : r ≤ 1 := Real.rpow_le_one ht.le ht' (by positivity)
  have hrn : r^n = t := Real.rpow_inv_natCast_pow ht.le hn
  have he : ∀ x, rate D x ^ n ≤ t ↔ x ∈ r • D := by
    intro x
    rw [← hrn,pow_le_pow_iff_left₀ (rate_nonneg hD x) hr.le hn,rate_le_iff hD hr]
  ext x
  constructor
  · rintro ⟨h,hx,hp⟩
    obtain ⟨y,hy,rfl⟩ := mem_smul_set.mp ((he x).mp h)
    exact mem_smul_set.mpr ⟨y,⟨hy,by
      change project D (r • y) ∈ U at hp
      rwa [project_smul hD hr] at hp⟩,rfl⟩
  · rintro ⟨y,⟨hy,hp⟩,rfl⟩
    have hle := (rate_iff hD).mpr hy
    change r • y ∈ _
    refine ⟨(he _).mpr (mem_smul_set.mpr ⟨y,hy,rfl⟩),(rate_iff hD).mp ?_,?_⟩
    · rw [rate_hom hD hr.le]
      exact (mul_le_of_le_one_right hr.le hle).trans hr'
    · change project D (r • y) ∈ U
      rw [project_smul hD hr]
      exact hp

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]

omit [Nontrivial X] in
theorem measurable_project (hD : Window D) : Measurable (project D) :=
  (rate_continuous hD).measurable.inv.smul measurable_id

theorem sector_dist (μ : Measure X) [μ.IsAddHaarMeasure] (hD : Window D) (U : Set X) (t : ℝ) :
    μ ({x | rate D x ^ n ≤ t} ∩ sector D U) = ENNReal.ofReal (min t 1) * μ (sector D U) := by
  rcases lt_or_ge 0 t with ht|ht
  · rcases le_total t 1 with ht'|ht'
    · rw [sector_scale hD U ht ht',μ.addHaar_smul_of_nonneg (by positivity),
        Real.rpow_inv_natCast_pow ht.le Module.finrank_pos.ne',min_eq_left ht']
    · have hs : sector D U ⊆ {x | rate D x ^ n ≤ t} := fun x hx =>
        (pow_le_one₀ (rate_nonneg hD x) ((rate_iff hD).mpr hx.1)).trans ht'
      rw [inter_eq_self_of_subset_right hs,min_eq_right ht',ENNReal.ofReal_one,one_mul]
  · rw [ENNReal.ofReal_of_nonpos ((min_le_left _ _).trans ht),zero_mul]
    apply measure_mono_null _ (measure_singleton (0:X) (μ := μ))
    intro x hx
    by_contra h
    exact (not_lt_of_ge (le_trans hx.1 ht)) (pow_pos (rate_pos hD h) _)

theorem sector_uniform (μ : Measure X) [μ.IsAddHaarMeasure] (hD : Window D) (U : Set X) :
    (μ.restrict (sector D U)).map (fun x => rate D x ^ n) =
      μ (sector D U) • (volume.restrict (Icc (0:ℝ) 1)) := by
  let := isFiniteMeasure_restrict.mpr (measure_ne_top_of_subset
    (show sector D U ⊆ D from inter_subset_left) (hD.compact.measure_lt_top (μ := μ)).ne)
  apply Measure.ext_of_Iic
  intro t
  have hf : Measurable (fun x => rate D x ^ n) := ((rate_continuous hD).pow n).measurable
  have he : Iic t ∩ Icc 0 1 = Icc 0 (min t 1) := by
    ext
    simp only [mem_inter_iff,mem_Iic,mem_Icc,le_min_iff]
    tauto
  rw [Measure.map_apply hf measurableSet_Iic,Measure.restrict_apply (hf measurableSet_Iic),
    Measure.smul_apply,Measure.restrict_apply measurableSet_Iic,he,Real.volume_Icc,sub_zero,
    smul_eq_mul,mul_comm]
  exact sector_dist μ hD U t

theorem joint (μ : Measure X) [μ.IsAddHaarMeasure] (hD : Window D) :
    (μ.restrict D).map (fun x => (project D x,rate D x ^ n)) =
      ((μ.restrict D).map (project D)).prod (volume.restrict (Icc (0:ℝ) 1)) := by
  let := isFiniteMeasure_restrict.mpr (hD.compact.measure_lt_top (μ := μ)).ne
  have hp := measurable_project hD
  have hf : Measurable (fun x => rate D x ^ n) := ((rate_continuous hD).pow n).measurable
  symm
  apply Measure.prod_eq
  intro U V hu hv
  have he := congrArg (fun ν : Measure ℝ => ν V) (sector_uniform μ hD U)
  change (Measure.map _ _) V = (_ • (volume.restrict (Icc (0:ℝ) 1))) V at he
  rw [Measure.map_apply hf hv,Measure.restrict_apply (hf hv),Measure.smul_apply,smul_eq_mul] at he
  rw [Measure.map_apply (hp.prodMk hf) (hu.prod hv),Measure.restrict_apply ((hp.prodMk hf) (hu.prod hv)),
    Measure.map_apply hp hu,Measure.restrict_apply (hp hu),inter_comm _ D]
  conv => rhs; rw [inter_comm _ D]
  unfold sector at he
  rw [← he]
  apply congrArg μ
  ext x
  simp only [mem_inter_iff,mem_preimage,mem_prod]
  tauto

theorem radial_map (μ : Measure X) [μ.IsAddHaarMeasure] (hD : Window D) :
    ((μ.restrict D).prod (volume.restrict (Icc (0:ℝ) 1))).map
      (fun p => p.2^((n:ℝ)⁻¹) • project D p.1) = μ.restrict D := by
  let f := fun p : X × ℝ => p.2^((n:ℝ)⁻¹) • p.1
  have hf : Measurable f := by unfold f; fun_prop
  let g := fun x => (project D x, rate D x ^ n)
  have hg : Measurable g := (measurable_project hD).prodMk ((rate_continuous hD).pow n).measurable
  have hj := joint μ hD
  have hfg : f ∘ g = id := by
    ext x
    simp only [Function.comp_apply,f,g,id_eq]
    rw [Real.pow_rpow_inv_natCast (rate_nonneg hD x) Module.finrank_pos.ne',reconstruct hD]
  have hu := Measure.map_prod_map (μ.restrict D) (volume.restrict (Icc (0:ℝ) 1))
    (measurable_project hD) (measurable_id (α := ℝ))
  rw [Measure.map_id,← hj] at hu
  have he := congrArg (Measure.map f) hu
  rw [Measure.map_map hf hg,hfg,Measure.map_id,Measure.map_map hf
    ((measurable_project hD).prodMap measurable_id)] at he
  exact he.symm

end Radial
end ConvexVol
end

end PartSectors

section PartNormals

/-! A Borel choice of the almost everywhere unique outward normal,
normalized to unit support height on a chosen reference body. -/
open MeasureTheory Set Filter Topology
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace ConvexVol
namespace Radial
open Caps Tilt Reverse

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    {D C K L : Set X} {x w : X}

def maximizers (D : Set X) (w : X) := {x | w ∈ sectionOf D ∧ ⟪w,x⟫ = rate D x}

theorem mono_maximizers (hD : Window D) : MonoRel (maximizers D) := by
  intro s t x hx y hy
  rw [inner_sub_left,inner_sub_right,inner_sub_right,hx.2,hy.2]
  linarith [rate_le hD hy.1 x,rate_le hD hx.1 y]

variable [MeasurableSpace X] [BorelSpace X]

theorem meas_maximizers (hD : Window D) (O : Set X) (ho : IsOpen O) :
    MeasurableSet (over (maximizers D) O) := by
  let G := O ×ˢ (univ : Set X)
  let _ : LocallyCompactSpace G := (ho.prod isOpen_univ).locallyCompactSpace
  let p := fun a : G => a.val.1
  let q := fun a : G => a.val.2
  have hp : Continuous p := continuous_fst.comp continuous_subtype_val
  have hq : Continuous q := continuous_snd.comp continuous_subtype_val
  let F := {a : G | q a ∈ maximizers D (p a)}
  have hf : IsClosed F := (isClosed_eq (hD.continuous.comp hp) continuous_const).inter
    (isClosed_eq (hp.inner hq) ((rate_continuous hD).comp hq))
  let _ : SigmaCompactSpace F := hf.sigmaCompactSpace
  let g := fun a : F => q a.val
  have hg : Continuous g := hq.comp continuous_subtype_val
  have he : over (maximizers D) O = range g := by
    ext x
    constructor
    · rintro ⟨v,hv,he⟩
      exact ⟨⟨⟨(v,x),hv,mem_univ _⟩,he⟩,rfl⟩
    · rintro ⟨a,rfl⟩
      exact ⟨_,a.val.property.1,a.property⟩
  obtain ⟨P,hP,hu⟩ := isSigmaCompact_range hg
  rw [he,← hu]
  exact MeasurableSet.iUnion fun i => (hP i).measurableSet

omit [MeasurableSpace X] [BorelSpace X] in
theorem maximizing_iff (hD : Window D) (hx : x ≠ 0) (hw : w ≠ 0) :
    x ∈ maximizers D (normalized D w) ↔ ⟪w,project D x⟫ = ht D w := by
  have hp := rate_pos hD hx
  have hh := ht_pos hD hw
  change (_ ∧ ⟪normalized D w,x⟫ = rate D x) ↔ _
  rw [and_iff_right (normal_mem hD hw)]
  unfold normalized project
  rw [real_inner_smul_left,real_inner_smul_right,inv_mul_eq_div,inv_mul_eq_div,
    div_eq_iff hh.ne',div_eq_iff hp.ne',mul_comm (ht D w)]

variable {μ : Measure X}
structure Normals (μ : Measure X) (D C : Set X) where
  base : Window D
  ref : Window C
  dir : X → X
  meas : Measurable dir
  unit : ∀ x, dir x ∈ sectionOf C
  normal : ∀ᵐ x ∂μ, ∀ w ∈ sectionOf C, ⟪w,project D x⟫ = ht D w ↔ w = dir x

variable [Nontrivial X] [μ.IsAddHaarMeasure]

theorem exists_normals (μ : Measure X) [μ.IsAddHaarMeasure] (hD : Window D) (hC : Window C) :
    Nonempty (Normals μ D C) := by
  classical
  obtain ⟨g,hg,hgu⟩ := reverse μ (mono_maximizers hD) (meas_maximizers hD)
  obtain ⟨w₀,hw₀⟩ := section_ne hC
  let f := fun x => if g x = 0 then w₀ else normalized C (g x)
  have hfm : Measurable f := by
    unfold f normalized
    exact Measurable.ite (measurableSet_eq_fun hg measurable_const) measurable_const
      ((hC.continuous.measurable.comp hg).inv.smul hg)
  have hfu : ∀ x, f x ∈ sectionOf C := by
    intro x
    unfold f
    split
    · exact hw₀
    · exact normal_mem hC (by assumption)
  refine ⟨⟨hD,hC,f,hfm,hfu,?_⟩⟩
  have hzero : ∀ᵐ x ∂μ, x ≠ (0:X) := measure_eq_zero_iff_ae_notMem.mp (measure_singleton _)
  filter_upwards [hgu,hzero] with x h hx
  obtain ⟨v,hv,hv'⟩ := reaches hD x
  have hgv := h v ⟨hv,hv'⟩
  have hv0 := section_ne_zero hD hv
  have he : f x = normalized C v := by simp only [f,hgv,ite_eq_right hv0]
  intro w hw
  constructor
  · intro htight
    have he' := h _ ((maximizing_iff hD hx (section_ne_zero hC hw)).mpr htight)
    rw [he,← hgv,he']
    change w = normalized C ((ht D w)⁻¹ • w)
    rw [normal_smul hC (inv_pos.mpr (ht_pos hD (section_ne_zero hC hw))) w]
    change w = (ht C w)⁻¹ • w
    rw [show ht C w = 1 from hw,inv_one,one_smul]
  · rintro rfl
    rw [he]
    have hm : ⟪v,project D x⟫ = 1 := by
      unfold project
      rw [real_inner_smul_right,hv',inv_mul_cancel₀ (rate_pos hD hx).ne']
    unfold normalized
    rw [real_inner_smul_left,hD.hom (inv_pos.mpr (ht_pos hC hv0)).le,hm,
      show ht D v = 1 from hv]

end Radial
end ConvexVol
end

end PartNormals

section PartShift

/-! The thickness of a layer in radial volume coordinates. -/
open Set Filter Topology
noncomputable section
namespace ConvexVol
namespace Radial

def inward (n : ℕ) (T s : ℝ) := (1-s/T)^((n:ℝ)⁻¹)
def drop (n : ℕ) (T s : ℝ) := T * (1-inward n T s)
def geometric (n : ℕ) (r : ℝ) := ∑ i ∈ Finset.range n, r^i

variable {n : ℕ} {T s : ℝ}

theorem inward_nonneg (n : ℕ) (ht : 0 < T) (hs : s ≤ T) : 0 ≤ inward n T s :=
  Real.rpow_nonneg (sub_nonneg.mpr ((div_le_one ht).mpr hs)) _

theorem inward_le (n : ℕ) (ht : 0 < T) (hs : 0 ≤ s) (hs' : s ≤ T) : inward n T s ≤ 1 :=
  Real.rpow_le_one (sub_nonneg.mpr ((div_le_one ht).mpr hs'))
    (sub_le_self _ (div_nonneg hs ht.le)) (by positivity)

theorem inward_pow (hn : n ≠ 0) (ht : 0 < T) (hs : s ≤ T) :
    inward n T s ^ n = 1-s/T :=
  Real.rpow_inv_natCast_pow (sub_nonneg.mpr ((div_le_one ht).mpr hs)) hn

theorem inward_tendsto (n : ℕ) (s : ℝ) :
    Tendsto (fun T => inward n T s) atTop (𝓝 1) := by
  have h : Tendsto (fun T : ℝ => 1-s/T) atTop (𝓝 1) := by
    simpa using (tendsto_id.const_div_atTop s).const_sub (1:ℝ)
  simpa only [inward,Real.one_rpow] using
    h.rpow_const (p := (n:ℝ)⁻¹) (.inl one_ne_zero)

theorem continuous_geometric (n : ℕ) : Continuous (geometric n) := by
  unfold geometric
  fun_prop

theorem geometric_one (n : ℕ) : geometric n 1 = n := by simp [geometric]

theorem drop_tendsto (hn : n ≠ 0) (s : ℝ) :
    Tendsto (fun T => drop n T s) atTop (𝓝 (s/n)) := by
  have h : Tendsto (fun T => geometric n (inward n T s)) atTop (𝓝 (n:ℝ)) := by
    simpa only [geometric_one,Function.comp_def] using
      (continuous_geometric n).continuousAt.tendsto.comp (inward_tendsto n s)
  have hp : 0 < (n:ℝ) := by positivity
  apply ((tendsto_const_nhds (x := s)).div h hp.ne').congr'
  filter_upwards [h.eventually (lt_mem_nhds hp),eventually_gt_atTop (0:ℝ),
    eventually_ge_atTop s] with T hT ht hs
  rw [Pi.div_apply,div_eq_iff (ne_of_gt hT),drop,mul_assoc,mul_comm (1-inward n T s),geometric,
    geom_sum_mul_neg,inward_pow hn ht hs,sub_sub_cancel,mul_div_cancel₀ _ ht.ne']

end Radial
end ConvexVol
end

end PartShift
open MeasureTheory Set Filter Topology
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace ConvexVol
namespace Radial
open Caps Tilt

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [Nontrivial X] {D H C : Set X} {x z w : X}
    {f : X → ℝ} {T R M : ℝ} {φ : ℝ → ℝ}
local notation "n" => Module.finrank ℝ X
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
theorem radial_integral (μ : Measure X) [μ.IsAddHaarMeasure] (hd : Window D)
    {G : X → ℝ} (hm : Measurable G) (hi : IntegrableOn G D μ) :
    (∫ x in D, G x ∂μ) =
      ∫ x in D, (∫ u in Icc (0:ℝ) 1, G (u^((n:ℝ)⁻¹) • project D x)) ∂μ := by
  let p := fun a : X × ℝ => a.2^((n:ℝ)⁻¹) • project D a.1
  have hp : Measurable p := by
    apply Measurable.smul _ ((measurable_project hd).comp measurable_fst)
    fun_prop
  have hj := radial_map μ hd
  change (Measure.map p _) = _ at hj
  change Integrable G (μ.restrict D) at hi
  rw [← hj] at hi
  conv => lhs; rw [← hj,integral_map hp.aemeasurable hm.aestronglyMeasurable]
  exact integral_prod (G ∘ p) (hi.comp_measurable hp)

end Radial
end ConvexVol
end
