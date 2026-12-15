module

public import Paper.Tiles
public import Paper.LiftDirections

@[expose] public section

section PartCover

/-! Covering every positive combination by the very same finite list
of tiles, and proving transversality of the two sets in each tile. -/
open Set Topology Filter
open scoped Pointwise
noncomputable section
namespace ConvexVol
namespace Volumes

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    {D H S T : Set X} {p : Set X × Set X}

theorem Tile.disjoint (h : Tile D H p) (hc : Convex ℝ D) (hc' : Convex ℝ H)
    (hp : p.1.Nonempty) (hq : p.2.Nonempty) :
    Disjoint (vectorSpan ℝ p.1) (vectorSpan ℝ p.2) := by
  apply Submodule.disjoint_def.mpr
  intro w hw hw'
  rw [vectorSpan_def] at hw hw'
  have h₁ := Paper.DirectionsLemma.segment_span h.convex₁ hp (v:=w) hw
  have h₂ := Paper.DirectionsLemma.segment_span h.convex₂ hq (v:=w) hw'
  obtain ⟨t,ht,hm,hm'⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    ((h₁.and h₂).filter_mono (nhdsWithin_le_nhds (s:=Ioi 0)))).exists
  obtain ⟨x,hx,y,hy,hxy⟩ := mem_sub.mp hm
  obtain ⟨r,hr,s,hs,hrs⟩ := mem_sub.mp hm'
  have hh : x - y = r - s := hxy.trans hrs.symm
  have heq : (1:ℝ) • x + (1:ℝ) • s = (1:ℝ) • y + (1:ℝ) • r := by
    simp only [one_smul]
    exact (sub_eq_sub_iff_add_eq_add.mp hh).trans (add_comm _ _)
  have h' := (h.compatible _ hx _ hs).unique (h.compatible _ hy _ hr) hc hc'
    (h.sub₁ hx) (h.sub₂ hs) (h.sub₁ hy) (h.sub₂ hr) zero_lt_one zero_lt_one heq
  rw [h'.1,sub_self] at hxy
  exact (smul_eq_zero.mp hxy.symm).resolve_left (show 0 < t from ht).ne'

def covered (F : Finset (Set X × Set X)) (a b : ℝ) :=
  ⋃ p ∈ F, mix a b p.1 p.2

theorem finite_cover (hs : S.Finite) (ht : T.Finite) :
    ∃ F : Finset (Set X × Set X),
      (∀ p ∈ F, Tile (convexHull ℝ S) (convexHull ℝ T) p) ∧
      ∀ a b : ℝ, 0 < a → 0 < b →
        mix a b (convexHull ℝ S) (convexHull ℝ T) = covered F a b := by
  let D := convexHull ℝ S
  let H := convexHull ℝ T
  let h := fun P : Set X × Set X => (convexHull ℝ P.1,convexHull ℝ P.2)
  let G := h '' (𝒫 S ×ˢ 𝒫 T) ∩ {p | Tile D H p}
  have hg : G.Finite := ((hs.powerset.prod ht.powerset).image h).inter_of_left _
  have hgood : ∀ p ∈ hg.toFinset, Tile D H p :=
    fun _ hp => (hg.mem_toFinset.mp hp).2
  have hc : Convex ℝ D := convex_convexHull _ _
  have hc' : Convex ℝ H := convex_convexHull _ _
  refine ⟨_,hgood,?_⟩
  intro a b ha hb
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,y,hy,he,hm⟩ := realize (hs.isCompact_convexHull ℝ)
      (ht.isCompact_convexHull ℝ) hc hc' ha hb hz
    obtain ⟨U,hu,hxu,huc⟩ := subhull hx
    obtain ⟨V,hv,hyv,hvc⟩ := subhull hy
    have hp : h (U,V) ∈ G := by
      refine ⟨⟨(U,V),⟨hu,hv⟩,rfl⟩,?_⟩
      exact ⟨(hs.subset hu).isCompact_convexHull ℝ,(ht.subset hv).isCompact_convexHull ℝ,
        convex_convexHull _ _,convex_convexHull _ _,convexHull_mono hu,convexHull_mono hv,
        fun _ h1 _ h2 => hm.moves hc hc' hx hy (huc _ h1) (hvc _ h2)⟩
    exact mem_iUnion₂.mpr ⟨h (U,V),hg.mem_toFinset.mpr hp,mem_image2.mpr ⟨x,hxu,y,hyv,he⟩⟩
  · intro hz
    obtain ⟨p,hp,hz⟩ := mem_iUnion₂.mp hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_image2.mp hz
    exact mem_image2.mpr ⟨x,(hgood _ hp).sub₁ hx,y,(hgood _ hp).sub₂ hy,rfl⟩

end Volumes
end ConvexVol
end

end PartCover
