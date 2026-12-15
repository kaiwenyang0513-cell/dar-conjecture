module

public import Paper.FaceGraphBorel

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

variable [MeasurableSpace E] [BorelSpace E]

namespace FaceBorel
variable {r : ℝ}

/-! ## Detecting injectivity and full rank by countably many tests -/

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] in
theorem collision (hd : Solid D) (π : X →L[ℝ] E) (r : ℝ) :
    IsCompact {u | ‖u‖ = 1 ∧ ∃ x ∈ face D u, ∃ y ∈ face D u,
      π x = π y ∧ r ≤ dist x y} := by
  let T : Set (X × X × X) := {p | p.2.1 ∈ face D p.1 ∧ p.2.2 ∈ face D p.1 ∧
    π p.2.1 = π p.2.2 ∧ r ≤ dist p.2.1 p.2.2}
  have hT : IsClosed T := by
    refine ((Face.closed_graph hd).preimage (continuous_fst.prodMk continuous_snd.fst)).inter ?_
    refine ((Face.closed_graph hd).preimage (continuous_fst.prodMk continuous_snd.snd)).inter ?_
    exact (isClosed_eq (π.continuous.comp continuous_snd.fst)
      (π.continuous.comp continuous_snd.snd)).inter
      (isClosed_le continuous_const (continuous_snd.fst.dist continuous_snd.snd))
  have he : {u | ‖u‖ = 1 ∧ ∃ x ∈ face D u, ∃ y ∈ face D u, π x = π y ∧ r ≤ dist x y} =
      Prod.fst '' ((sphere (0:X) 1 ×ˢ D ×ˢ D) ∩ T) := by
    ext u
    constructor
    · rintro ⟨hu,x,hx,y,hy,h⟩
      exact ⟨(u,x,y),⟨⟨mem_sphere_zero_iff_norm.mpr hu,hx.1,hy.1⟩,hx,hy,h⟩,rfl⟩
    · rintro ⟨⟨v,x,y⟩,⟨⟨hv,_⟩,hx,hy,h⟩,rfl⟩
      exact ⟨mem_sphere_zero_iff_norm.mp hv,x,hx,y,hy,h⟩
  rw [he]
  exact (((isCompact_sphere (0:X) 1).prod (hd.compact.prod hd.compact)).inter_right hT).image
    continuous_fst

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem one_to_one (hd : Solid D) (π : X →L[ℝ] E) :
    MeasurableSet {u | ‖u‖ = 1 ∧ InjOn π (face D u)} := by
  have he : {u | ‖u‖ = 1 ∧ InjOn π (face D u)} = sphere (0:X) 1 \
      ⋃ n : ℕ, {u | ‖u‖ = 1 ∧ ∃ x ∈ face D u, ∃ y ∈ face D u,
        π x = π y ∧ (1:ℝ)/(n+1) ≤ dist x y} := by
    ext u
    constructor
    · rintro ⟨hu,h⟩
      refine ⟨mem_sphere_zero_iff_norm.mpr hu,fun he => ?_⟩
      obtain ⟨n,_,x,hx,y,hy,hxy,hz⟩ := mem_iUnion.mp he
      rw [h hx hy hxy, dist_self] at hz
      exact (not_le.mpr (by positivity)) hz
    · rintro ⟨hu,h⟩
      have hu' := mem_sphere_zero_iff_norm.mp hu
      refine ⟨hu',fun x hx y hy he => ?_⟩
      by_contra hn
      obtain ⟨n,hd⟩ := exists_nat_one_div_lt (dist_pos.mpr hn)
      exact h (mem_iUnion.mpr ⟨n,hu',x,hx,y,hy,he,hd.le⟩)
  rw [he]
  exact isClosed_sphere.measurableSet.diff (MeasurableSet.iUnion fun n =>
    (collision hd π _).measurableSet)

theorem full (hd : Solid D) (π : X →L[ℝ] E) :
    MeasurableSet {u | ‖u‖ = 1 ∧ (interior (π '' face D u)).Nonempty} := by
  obtain ⟨V,hc,hv⟩ := TopologicalSpace.exists_countable_dense E
  have he : {u | ‖u‖ = 1 ∧ (interior (π '' face D u)).Nonempty} =
      ⋃ y ∈ V, {u | ‖u‖ = 1 ∧ y ∈ interior (π '' face D u)} := by
    ext u
    constructor
    · rintro ⟨hu,hn⟩
      obtain ⟨y,hy,hy'⟩ := hv.exists_mem_open isOpen_interior hn
      exact mem_iUnion₂.mpr ⟨y,hy,hu,hy'⟩
    · intro hh
      obtain ⟨y,_,hu,hy⟩ := mem_iUnion₂.mp hh
      exact ⟨hu,y,hy⟩
  rw [he]
  exact MeasurableSet.biUnion hc fun y _ => (inside hd π).preimage
    (measurable_id.prodMk measurable_const)

end FaceBorel

end Sections
end Paper
end
