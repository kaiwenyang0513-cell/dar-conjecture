module

public import Paper.ProductOverlap
public import Paper.CompactHull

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

open Oblique
variable {E F : Submodule ℝ X} {U W : Set X} {b : Bool} {r : ℝ}

/-! ## Extreme points of the intersection and the common boundary -/

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem extreme_frontier [Nontrivial X] {x : X} (hx : x ∈ K.extremePoints ℝ) :
    x ∈ frontier K := by
  refine ⟨subset_closure hx.1,?_⟩
  intro h
  obtain ⟨v,hv⟩ := exists_ne (0:X)
  have hh := mem_interior_iff_mem_nhds.mp h
  have h₁ : ∀ᶠ a : ℝ in 𝓝 0, x+a • v ∈ K :=
    (show Continuous (fun a : ℝ => x+a • v) by fun_prop).continuousAt.preimage_mem_nhds
      (by simpa only [zero_smul,add_zero] using hh)
  have h₂ : ∀ᶠ a : ℝ in 𝓝 0, x-a • v ∈ K :=
    (show Continuous (fun a : ℝ => x-a • v) by fun_prop).continuousAt.preimage_mem_nhds
      (by simpa only [zero_smul,sub_zero] using hh)
  obtain ⟨a,ha,ha',ha''⟩ := ((show ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a from self_mem_nhdsWithin).and
    ((h₁.and h₂).filter_mono nhdsWithin_le_nhds)).exists
  have he := hx.2 ha' ha'' ⟨(2:ℝ)⁻¹,2⁻¹,by norm_num,by norm_num,by norm_num,by module⟩
  exact smul_ne_zero ha.ne' hv (add_left_cancel (he.trans (add_zero x).symm))

omit [MeasurableSpace X] [BorelSpace X] in
theorem boundary_image (hc : IsCompl E F) {A : Set E} {B : Set F} {y : E} {z : F}
    (h : (y,z) ∈ frontier (A ×ˢ B)) :
    join hc (y,z) ∈ frontier (join hc '' (A ×ˢ B)) := by
  have he : join hc '' frontier (A ×ˢ B) = frontier (join hc '' (A ×ˢ B)) :=
    (join hc).toHomeomorph.image_frontier _
  rw [← he]
  exact mem_image_of_mem _ h

theorem common_extremes (hc : IsCompl E F) (hE : E ≠ ⊥) (hF : F ≠ ⊥)
    (hu : Factor b E U) (hw : Factor b F W) (hr : r ∈ Ioc (0:ℝ) 1) :
    ((U+r • W) ∩ (r • U+W)).extremePoints ℝ ⊆ frontier (U+r • W) ∩ frontier (r • U+W) := by
  have : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hE
  have : Nontrivial F := Submodule.nontrivial_iff_ne_bot.mpr hF
  have hu' := hu.scale hr.1
  have hw' := hw.scale hr.1
  have h₀ : r ∈ Icc (0:ℝ) 1 := ⟨hr.1.le,hr.2⟩
  rw [product_inter hc hu hw hr,smul_add_sets,← join_image hc hu'.2.2.1 hw'.2.2.1,
    ← image_extremePoints,extremePoints_prod,← join_image hc hu.2.2.1 hw'.2.2.1,
    ← join_image hc hu'.2.2.1 hw.2.2.1]
  rintro _ ⟨⟨y,z⟩,⟨hy,hz⟩,rfl⟩
  constructor
  · apply boundary_image
    rw [frontier_prod_eq]
    exact .inl ⟨subset_closure (hu.shrink h₀ hy.1),extreme_frontier hz⟩
  apply boundary_image
  rw [frontier_prod_eq]
  exact .inr ⟨extreme_frontier hy,subset_closure (hw.shrink h₀ hz.1)⟩

theorem common_boundary_hull (hc : IsCompl E F) (hE : E ≠ ⊥) (hF : F ≠ ⊥)
    (hu : Factor b E U) (hw : Factor b F W) (hr : r ∈ Ioc (0:ℝ) 1) :
    (U+r • W) ∩ (r • U+W) = convexHull ℝ (frontier (U+r • W) ∩ frontier (r • U+W)) := by
  have hk := window_join hc hu (hw.scale hr.1)
  have hl := window_join hc (hu.scale hr.1) hw
  have hi := hk.inter hl
  apply Hull.from_extremes hi.compact hi.convex _
    (inter_subset_inter hk.compact.isClosed.frontier_subset hl.compact.isClosed.frontier_subset)
    (common_extremes hc hE hF hu hw hr)
  exact (hk.compact.of_isClosed_subset isClosed_frontier
    hk.compact.isClosed.frontier_subset).inter_right isClosed_frontier

end Paper
end
