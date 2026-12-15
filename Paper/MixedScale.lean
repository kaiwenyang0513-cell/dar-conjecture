module

public import Paper.Lexicographic

@[expose] public section

section PartDeterminant

/-! Each pair of transverse convex patches contributes one monomial
to the volume. The formula includes lower-dimensional sums. -/
open Set Topology MeasureTheory
open scoped ENNReal Pointwise
noncomputable section
namespace ConvexVol
namespace Volumes

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    {P Q : Set X} {E F : Submodule ℝ X} {a b : ℝ}

def dilate (hc : IsCompl E F) (a b : ℝ) : X →ₗ[ℝ] X :=
  let e := E.prodEquivOfIsCompl F hc
  e.toLinearMap ∘ₗ
    (LinearMap.prodMap (a • (LinearMap.id : E →ₗ[ℝ] E)) (b • (LinearMap.id : F →ₗ[ℝ] F))) ∘ₗ
    e.symm.toLinearMap

theorem det_dilate (hc : IsCompl E F) (a b : ℝ) :
    LinearMap.det (dilate hc a b) =
      a ^ Module.finrank ℝ E * b ^ Module.finrank ℝ F := by
  unfold dilate
  dsimp only
  rw [LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_smul,
    LinearMap.det_id,LinearMap.det_id,mul_one,mul_one]

omit [FiniteDimensional ℝ X] in
theorem dilate_subspaces (hc : IsCompl E F) (a b : ℝ) {x y : X} (hx : x ∈ E) (hy : y ∈ F) :
    dilate hc a b (x+y) = a • x + b • y := by
  let e := E.prodEquivOfIsCompl F hc
  let w : E × F := (⟨x,hx⟩,⟨y,hy⟩)
  have he : e.symm (x+y) = w := e.symm_apply_apply w
  unfold dilate
  dsimp only [LinearMap.comp_apply,LinearEquiv.coe_coe]
  rw [he]
  rfl

omit [FiniteDimensional ℝ X] in
theorem dilate_mix (hc : IsCompl (vectorSpan ℝ P) (vectorSpan ℝ Q))
    (a b : ℝ) (hp : P.Nonempty) (hq : Q.Nonempty) :
    ∃ z : X, mix a b P Q = z +ᵥ (dilate hc a b '' (P+Q)) := by
  obtain ⟨x,hx⟩ := hp
  obtain ⟨y,hy⟩ := hq
  let L := dilate hc a b
  let z := a • x + b • y - L (x+y)
  have he : ∀ u ∈ P, ∀ v ∈ Q, z + L (u+v) = a • u + b • v := by
    intro u hu v hv
    have hh : L ((u-x)+(v-y)) = a • (u-x) + b • (v-y) :=
      dilate_subspaces hc a b (vsub_mem_vectorSpan ℝ hu hx) (vsub_mem_vectorSpan ℝ hv hy)
    rw [← add_sub_add_comm,map_sub,smul_sub,smul_sub] at hh
    unfold z
    rw [sub_add_eq_add_sub,add_sub_assoc,hh]
    abel
  refine ⟨z,?_⟩
  ext w
  constructor
  · rintro ⟨u,hu,v,hv,rfl⟩
    exact mem_vadd_set.mpr ⟨_,mem_image_of_mem _ (add_mem_add hu hv),he u hu v hv⟩
  · rintro ⟨_,⟨_,⟨u,hu,v,hv,rfl⟩,rfl⟩,rfl⟩
    exact mem_image2.mpr ⟨u,hu,v,hv,(he u hu v hv).symm⟩

omit [FiniteDimensional ℝ X] in
theorem span_mixed (P Q : Set X) (a b : ℝ) :
    vectorSpan ℝ (mix a b P Q) ≤ (vectorSpan ℝ P ⊔ vectorSpan ℝ Q) := by
  rw [vectorSpan_def ℝ (mix a b P Q)]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨x,hx,y,hy,rfl⟩,_,⟨u,hu,v,hv,rfl⟩,rfl⟩
  apply Submodule.mem_sup.mpr
  refine ⟨a • (x-u),(vectorSpan ℝ P).smul_mem _ (vsub_mem_vectorSpan ℝ hx hu),
    b • (y-v),(vectorSpan ℝ Q).smul_mem _ (vsub_mem_vectorSpan ℝ hy hv),?_⟩
  change _ = a • x + b • y - (a • u + b • v)
  rw [add_sub_add_comm,smul_sub,smul_sub]

variable [MeasurableSpace X] (μ : Measure X) [BorelSpace X] [μ.IsAddHaarMeasure]

theorem zero_volume (hh : ¬Codisjoint (vectorSpan ℝ P) (vectorSpan ℝ Q)) (a b : ℝ) :
    μ.real (mix a b P Q) = 0 := by
  have hn : affineSpan ℝ (mix a b P Q) ≠ ⊤ := by
    intro he
    apply hh
    rw [codisjoint_iff_le_sup,← AffineSubspace.direction_top ℝ X X,← he,direction_affineSpan]
    exact span_mixed _ _ _ _
  have hz := measure_mono_null (subset_affineSpan _ _) (μ.addHaar_affineSubspace _ hn)
  rw [measureReal_def,hz,ENNReal.toReal_zero]

theorem scale_volume (hd : Disjoint (vectorSpan ℝ P) (vectorSpan ℝ Q))
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    μ.real (mix a b P Q) =
      (a ^ Module.finrank ℝ (vectorSpan ℝ P) * b ^ Module.finrank ℝ (vectorSpan ℝ Q)) *
        μ.real (P+Q) := by
  by_cases hc : Codisjoint (vectorSpan ℝ P) (vectorSpan ℝ Q)
  · rcases P.eq_empty_or_nonempty with h|h
    · simp [h,mix]
    rcases Q.eq_empty_or_nonempty with h'|h'
    · simp [h',mix]
    obtain ⟨z,he⟩ := dilate_mix ⟨hd,hc⟩ a b h h'
    rw [he,measureReal_def,measure_vadd,μ.addHaar_image_linearMap,det_dilate,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _),abs_of_nonneg (by positivity)]
    rfl
  · have hz : μ.real (P+Q) = 0 := by simpa [mix] using zero_volume μ hc 1 1
    rw [zero_volume μ hc,hz,mul_zero]

end Volumes
end ConvexVol
end

end PartDeterminant
