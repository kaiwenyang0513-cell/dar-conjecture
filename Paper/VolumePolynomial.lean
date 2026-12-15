module

public import Paper.MixedPolynomial

@[expose] public section

section PartApproximate

/-! Approximation by polytopes from the inside and pointwise closure of
the polynomial space. -/
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal Pointwise
noncomputable section
namespace ConvexVol
namespace Volumes

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    {A B : Set X} {a b : ℝ}

omit [FiniteDimensional ℝ X] in
theorem mix_convex (ha : Convex ℝ A) (hb : Convex ℝ B) (a b : ℝ) :
    Convex ℝ (mix a b A B) := by
  rw [mix_as_sum]
  exact (ha.smul a).add (hb.smul b)

omit [FiniteDimensional ℝ X] in
theorem nested_convex {D : ℕ → Set X} (hm : Monotone D) (hc : ∀ i, Convex ℝ (D i)) :
    Convex ℝ (⋃ i, D i) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hy
  exact mem_iUnion.mpr ⟨max i j,hc _ (hm (le_max_left _ _) hi) (hm (le_max_right _ _) hj) ha hb hab⟩

theorem sample (ha : A.Nonempty) (hb : B.Nonempty) :
    ∃ S T : ℕ → Set X, Monotone S ∧ Monotone T ∧
      (∀ i, (S i).Finite ∧ S i ⊆ A) ∧ (∀ i, (T i).Finite ∧ T i ⊆ B) ∧
      ∀ a b, mix a b A B ⊆ closure (⋃ i, mix a b (convexHull ℝ (S i)) (convexHull ℝ (T i))) := by
  let W := A ×ˢ B
  have : Nonempty W := (ha.prod hb).to_subtype
  let u := denseSeq W
  let f := fun n => (u n).val.1
  let g := fun n => (u n).val.2
  let S := fun i => f '' Iic i
  let T := fun i => g '' Iic i
  refine ⟨S,T,fun _ _ h => image_mono (Iic_subset_Iic.mpr h),
    fun _ _ h => image_mono (Iic_subset_Iic.mpr h),?_,?_,?_⟩
  · exact fun i => ⟨(finite_Iic i).image f, image_subset_iff.mpr (fun j _ => (u j).property.1)⟩
  · exact fun i => ⟨(finite_Iic i).image g, image_subset_iff.mpr (fun j _ => (u j).property.2)⟩
  intro a b
  let F := fun p : W => a • p.val.1 + b • p.val.2
  have hc : Continuous F := by unfold F; fun_prop
  have hsub : F '' range u ⊆ ⋃ i, mix a b (convexHull ℝ (S i)) (convexHull ℝ (T i)) := by
    rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
    exact mem_iUnion.mpr ⟨n,mem_image2.mpr
      ⟨f n,subset_convexHull _ _ (mem_image_of_mem f (mem_Iic.mpr le_rfl)),
       g n,subset_convexHull _ _ (mem_image_of_mem g (mem_Iic.mpr le_rfl)),rfl⟩⟩
  apply Subset.trans _ ((image_closure_subset_closure_image hc).trans (closure_mono hsub))
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact ⟨⟨(x,y),hx,hy⟩,denseRange_denseSeq W _,rfl⟩

variable [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]
local notation "d" => Module.finrank ℝ X

theorem nested_limit (hk : IsCompact A) {D : ℕ → Set X}
    (hm : Monotone D) (hc : ∀ i, Convex ℝ (D i)) (hs : ∀ i, D i ⊆ A)
    (hd : A ⊆ closure (⋃ i, D i)) : Tendsto (fun i => μ.real (D i)) atTop (𝓝 (μ.real A)) := by
  have hsub := iUnion_subset hs
  have hfr := (nested_convex hm hc).addHaar_frontier μ
  have he : (⋃ i, D i) =ᵐ[μ] A := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hfr] with x hx
    apply propext
    refine ⟨fun hi => hsub hi,?_⟩
    intro hA
    by_contra hn
    exact hx ⟨hd hA,fun h => hn (interior_subset h)⟩
  have ht := tendsto_measure_iUnion_atTop (μ := μ) hm
  rw [measure_congr he] at ht
  exact (ENNReal.tendsto_toReal hk.measure_lt_top.ne).comp ht

theorem poly_degree (ha : A.Nonempty) (hb : B.Nonempty)
    (hk : IsCompact A) (hl : IsCompact B) (hc : Convex ℝ A) (hd : Convex ℝ B) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧ ∀ t : ℝ, 0 < t → t < 1 →
      p.eval t = μ.real (mix (1-t) t A B) := by
  obtain ⟨S,T,hm,hn,hs,ht,hcover⟩ := sample ha hb
  let U := fun i => convexHull ℝ (S i)
  let V := fun i => convexHull ℝ (T i)
  have hlim : Tendsto (fun i => curve μ (U i) (V i)) atTop (𝓝 (curve μ A B)) := by
    apply tendsto_pi_nhds.mpr
    intro t
    let F := fun i => mix (1-t.val) t.val (U i) (V i)
    have hmono : Monotone F := fun _ _ h => image2_subset
      (convexHull_mono (hm h)) (convexHull_mono (hn h))
    exact nested_limit μ (compact_mix _ _ hk hl) hmono
      (fun _ => mix_convex (convex_convexHull _ _) (convex_convexHull _ _) _ _)
      (fun i => image2_subset (convexHull_min (hs i).2 hc) (convexHull_min (ht i).2 hd))
      (hcover _ _)
  have hh : curve μ A B ∈ space d := (closed_space d).mem_of_tendsto hlim
    (Eventually.of_forall (fun i => polytopes μ (hs i).1 (ht i).1))
  obtain ⟨p,hp',hp⟩ := degree_basis hh
  exact ⟨p,hp',fun t h0 h1 => hp ⟨t,h0,h1⟩⟩

end Volumes
end ConvexVol
end

end PartApproximate

section PartMinkowski

/-! The volume polynomial on the entire closed segment of Minkowski
interpolants. The endpoint proof does not assume positive volume. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal Pointwise
noncomputable section
namespace ConvexVol
namespace Volumes

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [μ.IsAddHaarMeasure] {A B : Set X}

theorem end_value (hb : B.Nonempty) (hk : IsCompact A) (hl : IsCompact B)
    {f : ℝ → ℝ} (hc : Continuous f)
    (h : ∀ t : ℝ, 0 < t → t < 1 → f t = μ.real (mix (1-t) t A B)) :
    f 0 = μ.real A := by
  let l := 𝓝[>] (0 : ℝ)
  have ht : Tendsto f l (𝓝 (f 0)) := (hc.tendsto _).mono_left nhdsWithin_le_nhds
  have hi : ∀ᶠ t in l, t ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  apply le_antisymm
  · by_contra! hlt
    have hvol := (ENNReal.lt_ofReal_iff_toReal_lt (a := μ A) hk.measure_lt_top.ne).mpr hlt
    obtain ⟨O,hsub,ho,hm⟩ := exists_isOpen_lt_of_lt A _ hvol
    let F := fun p : ℝ × X × X => (1-p.1) • p.2.1 + p.1 • p.2.2
    have hF : Continuous F := by unfold F; fun_prop
    have hmem : ({0} : Set ℝ) ×ˢ A ×ˢ B ⊆ F ⁻¹' O := by
      rintro ⟨t,x,y⟩ ⟨ht',hx,hy⟩
      change t = 0 at ht'
      simpa [F,ht'] using hsub hx
    obtain ⟨I,W,hI,_,h₀,hW,hIW⟩ :=
      generalized_tube_lemma isCompact_singleton (hk.prod hl) (ho.preimage hF) hmem
    have hover : ∀ᶠ t in l, μ.real O < f t :=
      ht.eventually_const_lt (ENNReal.toReal_lt_of_lt_ofReal hm)
    obtain ⟨t,⟨⟨ht',hf⟩,hm'⟩⟩ := ((hi.and hover).and
      (show ∀ᶠ t in l, t ∈ I from mem_nhdsWithin_of_mem_nhds (hI.mem_nhds (h₀ rfl)))).exists
    rw [h t ht'.1 ht'.2] at hf
    have hs : mix (1-t) t A B ⊆ O := by
      rintro _ ⟨x,hx,y,hy,rfl⟩
      exact hIW (show (t,x,y) ∈ I ×ˢ W from ⟨hm',hW ⟨hx,hy⟩⟩)
    exact (not_le_of_gt hf) (measureReal_mono hs (ne_top_of_lt hm))
  · obtain ⟨y,hy⟩ := hb
    let g := fun t : ℝ => (1-t) ^ Module.finrank ℝ X * μ.real A
    have hg : Continuous g := by unfold g; fun_prop
    have hlim : Tendsto g l (𝓝 (μ.real A)) :=
      (hg.tendsto' 0 _ (by simp [g])).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto hlim ht ?_
    filter_upwards [hi] with t hti
    rw [h t hti.1 hti.2]
    exact Brunn.translate_sub μ (compact_mix _ _ hk hl).measure_lt_top.ne
      (sub_nonneg.mpr hti.2.le) (t • y) (fun x hx => mem_image2.mpr ⟨x,hx,y,hy,rfl⟩)

theorem minkowski (ha : A.Nonempty) (hb : B.Nonempty)
    (hk : IsCompact A) (hl : IsCompact B) (hc : Convex ℝ A) (hd : Convex ℝ B) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ Module.finrank ℝ X ∧
      ∀ t ∈ Icc (0:ℝ) 1, p.eval t = μ.real (mix (1-t) t A B) := by
  obtain ⟨p,hp,he⟩ := poly_degree μ ha hb hk hl hc hd
  refine ⟨p,hp,fun t ht => ?_⟩
  rcases ht.1.eq_or_lt with h|h
  · rw [← h,mix_as_sum,zero_smul_set hb,sub_zero,one_smul,add_zero]
    exact end_value μ hb hk hl p.continuous he
  rcases ht.2.eq_or_lt with h'|h'
  · have h₁ : ∀ t : ℝ, 0 < t → t < 1 → p.eval (1-t) = μ.real (mix (1-t) t B A) := by
      intro u hu hu'
      rw [he (1-u) (by linarith) (by linarith),sub_sub_cancel,mix_as_sum,mix_as_sum,add_comm]
    have h₂ := end_value μ ha hl hk
      (show Continuous (fun x : ℝ => p.eval (1-x)) from p.continuous.comp (continuous_const.sub continuous_id)) h₁
    rw [h',mix_as_sum,sub_self,zero_smul_set ha,one_smul,zero_add]
    simpa only [sub_zero] using h₂
  exact he _ h h'

end Volumes
end ConvexVol
end

end PartMinkowski
