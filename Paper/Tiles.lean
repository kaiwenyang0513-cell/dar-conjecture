module

public import Paper.Lexicographic

@[expose] public section

section PartTiles

/-! Simultaneous cells for all positive combinations of two polytopes. -/
open Set Topology
open scoped Pointwise
noncomputable section
namespace ConvexVol
namespace Volumes

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    {D H S T : Set X} {x y u v : X} {a b : ℝ}

def matched (D H : Set X) (x y : X) : Prop :=
  ∀ w : X, x + w ∈ D → y - w ∈ H → ¬ positive w

theorem realize (hd : IsCompact D) (hh : IsCompact H) (hc : Convex ℝ D) (hc' : Convex ℝ H)
    (ha : 0 < a) (hb : 0 < b) {z : X} (hz : z ∈ mix a b D H) :
    ∃ x ∈ D, ∃ y ∈ H, a • x + b • y = z ∧ matched D H x y := by
  let G := {p : X × X | a • p.1 + b • p.2 = z}
  let K := (D ×ˢ H) ∩ G
  have hg : IsClosed G := isClosed_eq (by fun_prop) continuous_const
  have hk : IsCompact K := (hd.prod hh).inter_right hg
  obtain ⟨x,hx,y,hy,hz⟩ := mem_image2.mp hz
  have hn : K.Nonempty := ⟨(x,y),⟨hx,hy⟩,hz⟩
  obtain ⟨_,⟨⟨u,v⟩,⟨⟨hu,hv⟩,he⟩,rfl⟩,hmax⟩ :=
    maximizer (coords X) (hk.image continuous_fst) (hn.image _)
  refine ⟨u,hu,v,hv,he,?_⟩
  intro w hw hw' hp
  let t := min a b
  have ht : 0 < t := lt_min ha hb
  have h1 := hc.add_smul_sub_mem hu hw (t := t/a)
    ⟨(div_pos ht ha).le,(div_le_one ha).mpr (min_le_left _ _)⟩
  have h2 := hc'.add_smul_sub_mem hv hw' (t := t/b)
    ⟨(div_pos ht hb).le,(div_le_one hb).mpr (min_le_right _ _)⟩
  rw [add_sub_cancel_left] at h1
  rw [sub_sub_cancel_left,smul_neg,← sub_eq_add_neg] at h2
  have hk' : (u + (t/a) • w, v - (t/b) • w) ∈ K := by
    refine ⟨⟨h1,h2⟩,?_⟩
    change a • (u + (t/a) • w) + b • (v - (t/b) • w) = z
    change a • u + b • v = z at he
    rw [smul_add,smul_sub,smul_smul,smul_smul,
      mul_div_cancel₀ _ ha.ne',mul_div_cancel₀ _ hb.ne',← he]
    abel
  have hnot : ¬ positive (u + (t/a) • w - u) := hmax _ (mem_image_of_mem _ hk')
  rw [add_sub_cancel_left] at hnot
  exact hnot (hp.smul (div_pos ht ha))

theorem matched.direction (h : matched D H x y) (hc : Convex ℝ D) (hc' : Convex ℝ H)
    (hx : x ∈ D) (hy : y ∈ H) (hu : u ∈ D) (hv : v ∈ H)
    (ha : 0 < a) (hb : 0 < b) (he : a • x + b • y = a • u + b • v) :
    ¬ positive (u-x) := by
  intro hp
  let t := min a b
  have ht : 0 < t := lt_min ha hb
  have h1 := hc.add_smul_sub_mem hx hu (t := t/b)
    ⟨(div_pos ht hb).le,(div_le_one hb).mpr (min_le_right _ _)⟩
  have h2 := hc'.add_smul_sub_mem hy hv (t := t/a)
    ⟨(div_pos ht ha).le,(div_le_one ha).mpr (min_le_left _ _)⟩
  have hm : a • (u-x) = b • (y-v) := by
    rw [smul_sub,smul_sub,sub_eq_sub_iff_add_eq_add]
    exact he.symm.trans (add_comm _ _)
  have he' : (t/b) • (u-x) = (t/a) • (y-v) := by
    have hv' := congrArg (fun z : X => (t/(a*b)) • z) hm
    simp only [smul_smul] at hv'
    rwa [show t/(a*b)*a=t/b by field_simp,show t/(a*b)*b=t/a by field_simp] at hv'
  apply h _ h1 _ (hp.smul (div_pos ht hb))
  rw [he',← neg_sub v y,smul_neg,sub_neg_eq_add]
  exact h2

theorem matched.unique (h : matched D H x y) (h' : matched D H u v)
    (hc : Convex ℝ D) (hc' : Convex ℝ H)
    (hx : x ∈ D) (hy : y ∈ H) (hu : u ∈ D) (hv : v ∈ H)
    (ha : 0 < a) (hb : 0 < b) (he : a • x + b • y = a • u + b • v) :
    x = u ∧ y = v := by
  have h1 := h.direction hc hc' hx hy hu hv ha hb he
  have h2 := h'.direction hc hc' hu hv hx hy ha hb he.symm
  have eq : x = u := (sub_eq_zero.mp (tie h1 (by rw [neg_sub]; exact h2))).symm
  rw [eq] at he
  exact ⟨eq,smul_right_injective X hb.ne' (add_left_cancel he)⟩

theorem matched.moves (h : matched D H x y)
    (hc : Convex ℝ D) (hc' : Convex ℝ H) (hx : x ∈ D) (hy : y ∈ H)
    (hu : carries D x u) (hv : carries H y v) : matched D H u v := by
  intro w hw hw' hp
  obtain ⟨s,hs,h1⟩ := hu _ hw
  obtain ⟨t,ht,h2⟩ := hv _ hw'
  rw [add_sub_cancel_left] at h1
  rw [sub_sub_cancel_left] at h2
  have hl := lt_min hs ht
  have h3 := shrink hc hx h1 hs hl.le (min_le_left _ _)
  have h4 := shrink hc' hy h2 ht hl.le (min_le_right _ _)
  rw [smul_neg,← sub_eq_add_neg] at h4
  exact h _ h3 h4 (hp.smul hl)

/-- A pair of compact convex patches on which all pairs are optimal. -/
structure Tile (D H : Set X) (p : Set X × Set X) : Prop where
  compact₁ : IsCompact p.1
  compact₂ : IsCompact p.2
  convex₁ : Convex ℝ p.1
  convex₂ : Convex ℝ p.2
  sub₁ : p.1 ⊆ D
  sub₂ : p.2 ⊆ H
  compatible : ∀ x ∈ p.1, ∀ y ∈ p.2, matched D H x y

variable {p q : Set X × Set X}

theorem Tile.inf (h : Tile D H p) (h' : Tile D H q) : Tile D H (p ⊓ q) :=
  ⟨h.compact₁.inter h'.compact₁,h.compact₂.inter h'.compact₂,
    h.convex₁.inter h'.convex₁,h.convex₂.inter h'.convex₂,
    inter_subset_left.trans h.sub₁,inter_subset_left.trans h.sub₂,
    fun _ hx _ hy => h.compatible _ hx.1 _ hy.1⟩

theorem Tile.inter (h : Tile D H p) (h' : Tile D H q) (hc : Convex ℝ D) (hc' : Convex ℝ H)
    (ha : 0 < a) (hb : 0 < b) :
    mix a b p.1 p.2 ∩ mix a b q.1 q.2 = mix a b (p ⊓ q).1 (p ⊓ q).2 := by
  ext z
  constructor
  · rintro ⟨⟨x,hx,y,hy,rfl⟩,⟨u,hu,v,hv,he⟩⟩
    obtain ⟨rfl,rfl⟩ := (h'.compatible _ hu _ hv).unique (h.compatible _ hx _ hy) hc hc'
      (h'.sub₁ hu) (h'.sub₂ hv) (h.sub₁ hx) (h.sub₂ hy) ha hb he
    exact mem_image2.mpr ⟨_,⟨hx,hu⟩,_,⟨hy,hv⟩,rfl⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨mem_image2.mpr ⟨_,hx.1,_,hy.1,rfl⟩,mem_image2.mpr ⟨_,hx.2,_,hy.2,rfl⟩⟩

end Volumes
end ConvexVol
end

end PartTiles
