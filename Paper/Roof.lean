module

public import Paper.VolumePolynomial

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

namespace Moments
open ConvexVol.Volumes

/-! ## Adding one interval of affine length -/

structure Shape (A : Set X) : Prop where
  compact : IsCompact A
  convex : Convex ℝ A
  ne : A.Nonempty

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem shape (hd : Window D) : Shape D := ⟨hd.compact,hd.convex,hd.ne⟩

abbrev Above (X : Type*) := WithLp 2 (X × ℝ)
abbrev Covector (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] := X →L[ℝ] ℝ

variable {A B : Set X} {u : Covector X} {R a b : ℝ}

def roof (A : Set X) (u : Covector X) (R : ℝ) : Set (Above X) :=
  {z | z.fst ∈ A ∧ 0 ≤ z.snd ∧ z.snd ≤ R + u z.fst}

def Room (A : Set X) (u : Covector X) (R : ℝ) : Prop := ∀ x ∈ A, 0 < R + u x

section algebra
omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]

theorem make_room (ha : IsCompact A) (hb : IsCompact B) (u : Covector X) :
    ∃ R, Room A u R ∧ Room B u R := by
  obtain ⟨C,hC⟩ := (ha.union hb).exists_bound_of_continuousOn u.continuous.continuousOn
  have h : Room (A ∪ B) u (C+1) := by
    intro x hx
    have h := hC _ hx
    rw [Real.norm_eq_abs] at h
    linarith only [(abs_le.mp h).1]
  exact ⟨_,fun x hx => h x (.inl hx),fun x hx => h x (.inr hx)⟩

theorem roof_compact (ha : IsCompact A) (u : Covector X) (R : ℝ) :
    IsCompact (roof A u R) := by
  have hf : Continuous (WithLp.fst : Above X → X) := (WithLp.fstL 2 ℝ X ℝ).continuous
  have hg : Continuous (WithLp.snd : Above X → ℝ) := (WithLp.sndL 2 ℝ X ℝ).continuous
  have hc : IsClosed (roof A u R) := (ha.isClosed.preimage hf).inter
    ((isClosed_le continuous_const hg).inter
      (isClosed_le hg (continuous_const.add (u.continuous.comp hf))))
  obtain ⟨C,hC⟩ := ha.exists_bound_of_continuousOn u.continuous.continuousOn
  have hcp := (WithLp.homeomorphProd 2 X ℝ).isCompact_preimage.mpr
    (ha.prod (isCompact_Icc (a:=(0:ℝ)) (b:=R+C)))
  refine hcp.of_isClosed_subset hc ?_
  intro z hz
  have h := hC z.fst hz.1
  rw [Real.norm_eq_abs] at h
  exact ⟨hz.1,hz.2.1,hz.2.2.trans (add_le_add le_rfl (le_abs_self _ |>.trans h))⟩

theorem affine_roof (u : Covector X) (R : ℝ) (x y : X) (hab : a+b=1) :
    R+u (a • x + b • y) = a*(R+u x)+b*(R+u y) := by
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  linear_combination -R * hab

theorem roof_step {z w : Above X} (hz : z ∈ roof A u R) (hw : w ∈ roof B u R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    a • z + b • w ∈ roof (mix a b A B) u R := by
  refine ⟨mem_image2.mpr ⟨_,hz.1,_,hw.1,rfl⟩,
    add_nonneg (mul_nonneg ha hz.2.1) (mul_nonneg hb hw.2.1),?_⟩
  change a*z.snd + b*w.snd ≤ R+u (a • z.fst + b • w.fst)
  rw [affine_roof _ _ _ _ hab]
  exact add_le_add (mul_le_mul_of_nonneg_left hz.2.2 ha) (mul_le_mul_of_nonneg_left hw.2.2 hb)

theorem roof_shape (ha : Shape A) (h : Room A u R) : Shape (roof A u R) := by
  refine ⟨roof_compact ha.compact _ _,?_,?_⟩
  · intro z hz w hw a b ha' hb' hab
    exact ⟨ha.convex hz.1 hw.1 ha' hb' hab,(roof_step hz hw ha' hb' hab).2⟩
  obtain ⟨x,hx⟩ := ha.ne
  exact ⟨WithLp.toLp 2 (x,0),hx,le_rfl,(h _ hx).le⟩

theorem Room.mix (hr : Room A u R) (hs : Room B u R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) : Room (Volumes.mix a b A B) u R := by
  rintro _ ⟨x,hx,y,hy,rfl⟩
  rw [affine_roof _ _ _ _ hab]
  rcases ha.eq_or_lt with h|h
  · have hb' : 0 < b := by linarith
    exact add_pos_of_nonneg_of_pos (mul_nonneg ha (hr _ hx).le) (mul_pos hb' (hs _ hy))
  exact add_pos_of_pos_of_nonneg (mul_pos h (hr _ hx)) (mul_nonneg hb (hs _ hy).le)

theorem roof_mix (hr : Room A u R) (hs : Room B u R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    mix a b (roof A u R) (roof B u R) = roof (mix a b A B) u R := by
  apply Subset.antisymm
  · rintro _ ⟨z,hz,w,hw,rfl⟩
    exact roof_step hz hw ha hb hab
  intro z hz
  have hv := hr.mix hs ha hb hab _ hz.1
  let c := z.snd/(R+u z.fst)
  have hc : 0 ≤ c := div_nonneg hz.2.1 hv.le
  have hc' : c ≤ 1 := (div_le_one hv).mpr hz.2.2
  let lift := fun x => WithLp.toLp 2 (x,c*(R+u x))
  have hm : ∀ {D : Set X}, Room D u R → ∀ x ∈ D, lift x ∈ roof D u R := by
    intro D hD x hx
    exact ⟨hx,mul_nonneg hc (hD x hx).le,mul_le_of_le_one_left (hD x hx).le hc'⟩
  obtain ⟨x,hx,y,hy,he⟩ := hz.1
  refine mem_image2.mpr ⟨_,hm hr x hx,_,hm hs y hy,?_⟩
  change a • x + b • y = z.fst at he
  apply (WithLp.linearEquiv 2 ℝ (X × ℝ)).injective
  refine Prod.ext he ?_
  change a*(c*(R+u x))+b*(c*(R+u y)) = z.snd
  rw [show a*(c*(R+u x))+b*(c*(R+u y)) = c*(a*(R+u x)+b*(R+u y)) by ring,
    ← affine_roof _ _ _ _ hab,he]
  exact div_mul_cancel₀ _ hv.ne'

end algebra

def liftMeasure (μ : Measure X) : Measure (Above X) :=
  (μ.prod (volume : Measure ℝ)).map (WithLp.prodContinuousLinearEquiv 2 ℝ X ℝ).symm

instance liftMeasure_haar : (liftMeasure μ).IsAddHaarMeasure :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ X ℝ).symm.isAddHaarMeasure_map _

theorem roof_integral (μ : Measure X) [μ.IsAddHaarMeasure] (ha : IsCompact A) (h : Room A u R)
    {g : X → ℝ} (hg : Continuous g) :
    (∫ z in roof A u R, g z.fst ∂liftMeasure μ) =
      ∫ x in A, (R+u x)*g x ∂μ := by
  have h₁ := roof_compact ha u R
  have h₂ := (WithLp.homeomorphProd 2 X ℝ).symm.isCompact_preimage.mpr h₁
  let S : Set (X × ℝ) := (WithLp.toLp 2) ⁻¹' roof A u R
  have hS : IsCompact S := h₂
  have hi : IntegrableOn (fun z : X × ℝ => g z.1) S (μ.prod volume) :=
    (hg.comp continuous_fst).continuousOn.integrableOn_compact hS
  have hc : Continuous (fun z : Above X => g z.fst) :=
    hg.comp (WithLp.fstL 2 ℝ X ℝ).continuous
  unfold liftMeasure
  rw [setIntegral_map h₁.measurableSet hc.aestronglyMeasurable
    (WithLp.prodContinuousLinearEquiv 2 ℝ X ℝ).symm.continuous.aemeasurable]
  change (∫ z in S, g z.1 ∂μ.prod volume) = _
  rw [← integral_indicator hS.measurableSet,integral_prod _ (hi.integrable_indicator hS.measurableSet),
    ← integral_indicator ha.measurableSet]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx]
    have he : (fun y => S.indicator (fun z => g z.1) (x,y)) =
        (Icc 0 (R+u x)).indicator (fun _ => g x) := by
      funext y
      simp [indicator,S,roof,hx,mem_Icc]
    rw [he,integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc,sub_zero,
      max_eq_left (h _ hx).le,smul_eq_mul]
  rw [indicator_of_notMem hx]
  simp [indicator,S,roof,hx]

end Moments

end Paper
end
