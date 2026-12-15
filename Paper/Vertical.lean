module

public import Paper.Frame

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

/-! ## Vertical intervals above the projection -/

def fiber (F : Frame X Y) (e : X) (D : Set X) (y : Y) : Set ℝ :=
  {s | F.join e y s ∈ D}

def trimmed (D : Set X) (e : X) (t : ℝ) := D ∩ ((-(t • e)) +ᵥ D)

section geometry
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

theorem Normal.full (he : F.Normal e) (hr : mY+1 = d) :
    Function.Surjective (up he).emb :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (rank_vertical.trans hr)).mp (up he).emb.injective

def chart (he : F.Normal e) (hr : mY+1 = d) : Vertical Y ≃ₗᵢ[ℝ] X :=
  LinearIsometryEquiv.ofSurjective _ (he.full hr)

theorem Normal.decompose (he : F.Normal e) (hr : mY+1 = d) (x : X) :
    F.join e (F.proj x) ⟪e,x⟫ = x := by
  obtain ⟨p,rfl⟩ := he.full hr x
  change F.join e (F.proj (F.join e p.ofLp.1 p.ofLp.2))
    ⟪e,F.join e p.ofLp.1 p.ofLp.2⟫ = F.join e p.ofLp.1 p.ofLp.2
  rw [he.first,he.last]

section elementary
omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

theorem Normal.line (he : F.Normal e) (y : Y) : Isometry (F.join e y) := by
  rw [isometry_iff_dist_eq]
  intro r s
  rw [join,join,dist_add_left,dist_eq_norm,← sub_smul,norm_smul,he.unit,mul_one,dist_eq_norm]

theorem Normal.compact (he : F.Normal e) (hc : IsCompact D) (y : Y) :
    IsCompact (F.fiber e D y) :=
  (he.line y).isClosedEmbedding.isCompact_preimage hc

theorem convex_fiber (F : Frame X Y) (e : X) (hc : Convex ℝ D) (y : Y) :
    Convex ℝ (F.fiber e D y) := by
  intro r hr s hs a b ha hb hab
  have h := hc (show F.join e y r ∈ D from hr) (show F.join e y s ∈ D from hs) ha hb hab
  change F.join e y (a*r+b*s) ∈ D
  unfold join at h ⊢
  rw [smul_add,smul_add,add_add_add_comm,← add_smul,hab,one_smul,
    smul_smul,smul_smul,← add_smul] at h
  exact h

theorem compact_trimmed (hd : IsCompact D) (e : X) (t : ℝ) :
    IsCompact (trimmed D e t) := hd.inter (hd.vadd _)

theorem mem_trimmed {t : ℝ} {x : X} :
    x ∈ trimmed D e t ↔ x ∈ D ∧ x + t • e ∈ D := by
  rw [trimmed,mem_inter_iff,mem_vadd_set_iff_neg_vadd_mem,vadd_eq_add,neg_neg,add_comm]

theorem fiber_trimmed (F : Frame X Y) (y : Y) (e : X) (D : Set X) (t s : ℝ) :
    s ∈ F.fiber e (trimmed D e t) y ↔ s ∈ F.fiber e D y ∧ s+t ∈ F.fiber e D y := by
  simp only [fiber,mem_ofPred_eq,mem_trimmed,join,add_smul,add_assoc]

theorem Normal.empty (he : F.Normal e) {y : Y} (hy : y ∉ F.proj '' D) :
    F.fiber e D y = ∅ := by
  exact eq_empty_iff_forall_notMem.mpr (fun s hs => hy ⟨_,hs,he.first _ _⟩)

theorem Normal.interval (he : F.Normal e) (hc : IsCompact D) (hv : Convex ℝ D) {y : Y}
    (hn : (F.fiber e D y).Nonempty) :
    ∃ a b : ℝ, a ≤ b ∧ F.fiber e D y = Icc a b := by
  obtain ⟨a,ha⟩ := (he.compact hc y).exists_isLeast hn
  obtain ⟨b,hb⟩ := (he.compact hc y).exists_isGreatest hn
  exact ⟨a,b,ha.2 hb.1,Subset.antisymm (fun _ hx => ⟨ha.2 hx,hb.2 hx⟩)
    ((F.convex_fiber e hv y).ordConnected.out ha.1 hb.1)⟩

theorem Normal.slab_length (he : F.Normal e) (hc : IsCompact D) (hv : Convex ℝ D) (y : Y)
    {t : ℝ} (ht : 0 ≤ t) :
    volume.real (F.fiber e D y) - volume.real (F.fiber e (trimmed D e t) y) =
      min t (volume.real (F.fiber e D y)) := by
  rcases (F.fiber e D y).eq_empty_or_nonempty with h|h
  · have he' : F.fiber e (trimmed D e t) y = ∅ := by
      ext s
      rw [fiber_trimmed,h]
      simp
    rw [he',h,measureReal_empty,sub_zero,min_eq_right ht]
  obtain ⟨a,b,hab,hf⟩ := he.interval hc hv h
  have hs : F.fiber e (trimmed D e t) y = Icc a (b-t) := by
    ext s
    simp only [fiber_trimmed,hf,mem_Icc]
    constructor
    · rintro ⟨⟨h₁,_⟩,_,h₂⟩; exact ⟨h₁,by linarith⟩
    rintro ⟨h₁,h₂⟩
    exact ⟨⟨h₁,by linarith⟩,by linarith,by linarith⟩
  rw [hf,hs,Real.volume_real_Icc_of_le hab,Real.volume_real_Icc]
  rcases le_total t (b-a) with hle|hle
  · rw [min_eq_left hle,max_eq_left (by linarith)]
    ring
  rw [min_eq_right hle,max_eq_right (by linarith),sub_zero]

theorem lift_interior (F : Frame X Y) (hd : Window D) {y : Y}
    (hy : y ∈ interior (F.proj '' D)) : ∃ x ∈ interior D, F.proj x = y := by
  have hm : ∀ᶠ r : ℝ in 𝓝[>] 1, r • y ∈ F.proj '' D := by
    have h : Tendsto (fun r : ℝ => r • y) (𝓝[>] 1) (𝓝 y) := by
      have hc : Continuous (fun r : ℝ => r • y) := continuous_id.smul continuous_const
      exact (show Tendsto (fun r : ℝ => r • y) (𝓝 1) (𝓝 y) by
        simpa only [one_smul] using hc.tendsto 1).mono_left nhdsWithin_le_nhds
    exact h.eventually (mem_interior_iff_mem_nhds.mp hy)
  obtain ⟨r,⟨x,hx,he⟩,hr⟩ := (hm.and self_mem_nhdsWithin).exists
  have hr' : 1 < r := hr
  have hp := zero_lt_one.trans hr'
  have h := hd.convex.combo_self_interior_mem_interior hx hd.zero (inv_pos.mpr hp).le
    (sub_pos.mpr (inv_lt_one_of_one_lt₀ hr')) (add_sub_cancel _ _)
  rw [smul_zero,add_zero] at h
  exact ⟨_,h,by rw [map_smul,he,inv_smul_smul₀ hp.ne']⟩

end elementary

theorem Normal.fiber_pos (he : F.Normal e) (hr : mY+1 = d) (hd : Window D) {y : Y}
    (hy : y ∈ interior (F.proj '' D)) : 0 < volume.real (F.fiber e D y) := by
  obtain ⟨x,hx,rfl⟩ := F.lift_interior hd hy
  have hh : ((F.join e (F.proj x)) ⁻¹' interior D).Nonempty :=
    ⟨⟪e,x⟫,by rw [mem_preimage,he.decompose hr];exact hx⟩
  exact ENNReal.toReal_pos (((isOpen_interior.preimage (he.line _).continuous).measure_pos volume hh).trans_le
    (measure_mono (preimage_mono interior_subset))).ne' (he.compact hd.compact _).measure_lt_top.ne

end geometry

end Frame

end Paper
end
