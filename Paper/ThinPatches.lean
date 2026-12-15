module

public import Paper.Packing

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

namespace DirectionsLemma

variable {u p : X} {t : ℝ}

section
omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]

theorem shrink (hd : Window D) (ht : 0 ≤ t) (hs : t ≤ 1) : t • D ⊆ D := by
  rintro _ ⟨x,hx,rfl⟩
  exact hd.convex.smul_mem_of_zero_mem (interior_subset hd.zero) hx ⟨ht,hs⟩

theorem patch_lower (hd : Window D) (hp : p ∈ D) (ht : 0 < t) (hs : t < 1)
    {r : ℝ} (hr : closedBall (0:X) r ⊆ D) :
    (1-t) • p +ᵥ ((t/2) • closedBall (0:X) r) ⊆ patch D ((1-t) • p) := by
  rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
  have hn : -v ∈ closedBall (0:X) r := by simpa using hv
  have hh := hd.convex hp (hr hv) (sub_nonneg.mpr hs.le) ht.le (sub_add_cancel _ _)
  have hh' := hd.convex hp (hr hn) (sub_nonneg.mpr hs.le) ht.le (sub_add_cancel _ _)
  simp only [vadd_eq_add]
  constructor
  · convert hh using 1
    module
  convert hh' using 1
  module

theorem patch_thin (hd : Window D) (hp : p ∈ face D u) (hu : u ≠ 0)
    (ht : 0 < t) (hs : t < 1/2) :
    patch D ((1-t) • p) ⊆ D \ ((1-2*t) • D) := by
  intro w hw
  refine ⟨patch_sub hd.convex _ hw,fun hh => ?_⟩
  have hm := hd.le u hw.2
  have he := (hd.smul (show 0 < 1-2*t by linarith)).le u hh
  rw [Face.height_scale hd.toSolid (by linarith)] at he
  rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,hp.2] at hm
  linarith [mul_pos ht (ht_pos hd hu)]

end

theorem uniform_lower (μ : Measure X) [μ.IsAddHaarMeasure] (hd : Window D)
    (ht : 0 < t) (hs : t < 1) : ∃ a : ℝ, 0 < a ∧ ∀ p ∈ D,
      a ≤ μ.real (patch D ((1-t) • p)) := by
  obtain ⟨r,hr,hh⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hd.zero)
  have hB := (Laplace.ball_shape (X:=X) hr).smul (half_pos ht)
  refine ⟨_,hB.pos μ,fun p hp => ?_⟩
  rw [← vol_translate μ _ ((1-t) • p)]
  exact measureReal_mono (patch_lower hd hp ht hs hh) (patch_compact hd.toSolid _).measure_lt_top.ne

theorem enlarged_volume (μ : Measure X) [μ.IsAddHaarMeasure] (D : Set X) (x y : X) :
    μ.real (enlarged D x y) = 8^d * μ.real (patch D (x+y)) := by
  rw [enlarged,vol_translate,scaled_volume μ _ (by norm_num : (0:ℝ) ≤ 8)]

/-- Pairs of support points facing the same direction, tagged by the two bodies. -/
def paired (K L : Set X) :=
  {z : X × X | ∃ u : X, ‖u‖ = 1 ∧ z.1 ∈ face K u ∧ z.2 ∈ face L u}

def differences (K L : Set X) := (fun z : X × X => z.1 - z.2) '' paired K L

omit [MeasurableSpace X] [BorelSpace X] in
theorem paired_compact (hk : Solid K) (hl : Solid L) : IsCompact (paired K L) := by
  let G := {p : X × (X × X) | p.2.1 ∈ face K p.1 ∧ p.2.2 ∈ face L p.1}
  have hc : IsClosed G := ((Face.closed_graph hk).preimage
    (continuous_fst.prodMk continuous_snd.fst)).inter
      ((Face.closed_graph hl).preimage (continuous_fst.prodMk continuous_snd.snd))
  have he : paired K L = Prod.snd '' (((sphere (0:X) 1) ×ˢ (K ×ˢ L)) ∩ G) := by
    ext z
    constructor
    · rintro ⟨u,hu,hk',hl'⟩
      exact ⟨(u,z),⟨⟨mem_sphere_zero_iff_norm.mpr hu,hk'.1,hl'.1⟩,hk',hl'⟩,rfl⟩
    rintro ⟨⟨u,z⟩,⟨⟨hu,_⟩,hk',hl'⟩,rfl⟩
    exact ⟨u,mem_sphere_zero_iff_norm.mp hu,hk',hl'⟩
  rw [he]
  exact (((isCompact_sphere _ _).prod (hk.compact.prod hl.compact)).inter_right hc).image continuous_snd

omit [MeasurableSpace X] [BorelSpace X] in
theorem differences_compact (hk : Solid K) (hl : Solid L) : IsCompact (differences K L) :=
  (paired_compact hk hl).image (continuous_fst.sub continuous_snd)

end DirectionsLemma

end Paper
end
