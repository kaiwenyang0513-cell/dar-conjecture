module

public import Paper.CommonTangent
public import Paper.LogCone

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

namespace Sections
open ConvexVol.Radial Metric SupportSets CutFamily
variable {P Q R : Set X} {s γ ε η a b α β r : ℝ} {N : ℕ} [NeZero N] {U : Rotation X N}
    {u x y z : X}

open DirectionsLemma
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Generators K L} {π : X →L[ℝ] E} {F H : Set E}

omit [MeasurableSpace X] [BorelSpace X]

/-! ## Full-dimensional projections and interiors of Minkowski sums -/

omit [FiniteDimensional ℝ X] in
theorem projected_solid (hd : Solid D) (h : ∀ z, ∃ v ∈ tangent D u, π v = z) :
    Solid (π '' face D u) := by
  have hc := (Face.convex hd.convex u).linear_image π.toLinearMap
  refine ⟨(Face.compact hd.compact u).image π.continuous,hc,?_⟩
  obtain ⟨x,hx,he⟩ := hd.attains u
  have hn : (π '' face D u).Nonempty := ⟨_,mem_image_of_mem _ (show x ∈ face D u from ⟨hx,he⟩)⟩
  apply hc.interior_nonempty_iff_affineSpan_eq_top.mpr
  apply (AffineSubspace.direction_eq_top_iff_of_nonempty (hn.mono
    (subset_affineSpan ℝ _))).mp
  rw [direction_affineSpan,vectorSpan_def]
  have hs : Submodule.map π.toLinearMap (tangent D u) = ⊤ :=
    Submodule.eq_top_iff'.mpr fun z => Submodule.mem_map.mpr (h z)
  rw [tangent,Submodule.map_span,Set.image_sub] at hs
  exact hs

omit [FiniteDimensional ℝ E] in
theorem interior_total (hf : Convex ℝ F) (hg : Convex ℝ H)
    (hn : (interior F).Nonempty) (hm : (interior H).Nonempty) :
    interior (F+H) = interior F + interior H := by
  refine Subset.antisymm (fun z hz => ?_) ?_
  · obtain ⟨x,hx⟩ := hn
    obtain ⟨y,hy⟩ := hm
    obtain ⟨w,hw,c,r,hc,hd,he,rfl⟩ :=
      Compound.extend_inside isOpen_interior hz (x+y)
    obtain ⟨p,hp,q,hq,rfl⟩ := interior_subset hw
    exact mem_add.mpr ⟨_,hf.combo_interior_closure_mem_interior hx (subset_closure hp) hc hd.le he,
      _,hg.combo_interior_closure_mem_interior hy (subset_closure hq) hc hd.le he,
      by rw [smul_add,smul_add]; abel⟩
  · rintro _ ⟨x,hx,y,hy,rfl⟩
    exact interior_sum hx (interior_subset hy)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ X] in
theorem project_scale (π : X →L[ℝ] E) (a : ℝ) (D : Set X) :
    π '' (a • D) = a • (π '' D) := by
  ext y
  simp only [mem_image,mem_smul_set]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,(map_smul π a x).symm⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,map_smul π a x⟩

end Sections
end Paper
end
