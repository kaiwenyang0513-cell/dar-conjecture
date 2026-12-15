module

public import Paper.RankTests
public import Paper.FiniteCharts
public import Paper.FaceSections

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

/-! ## A measurable set of normals for each coordinate minor -/

omit [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E] in
theorem bijective (hd : Solid D) (hi : InjOn π (face D u))
    (hn : (interior (π '' face D u)).Nonempty) :
    Function.Bijective (π.toLinearMap.domRestrict (tangent D u)) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    refine LinearMap.ker_eq_bot'.mpr fun v hv => Subtype.ext ?_
    change π v = 0 at hv
    obtain ⟨t,ht,hs⟩ := (((small hd u v.property).filter_mono
      (nhdsWithin_le_nhds (s:=Ioi 0))).and self_mem_nhdsWithin).exists
    obtain ⟨x,hx,y,hy,hxy⟩ := Set.mem_sub.mp ht
    have hp : π x = π y := by rw [← sub_eq_zero,← map_sub,hxy,map_smul,hv,smul_zero]
    have ht' : t • v.val = 0 := hxy.symm.trans (sub_eq_zero.mpr (hi hx hy hp))
    exact (smul_eq_zero.mp ht').resolve_left (ne_of_gt (show 0 < t from hs))
  · have hc : Convex ℝ (π '' face D u) := (Face.convex hd.convex u).linear_image π.toLinearMap
    have hf := hc.interior_nonempty_iff_affineSpan_eq_top.mp hn
    have he : Submodule.map π.toLinearMap (tangent D u) = ⊤ := by
      rw [tangent,Submodule.map_span,Set.image_sub]
      have he' := congrArg AffineSubspace.direction hf
      rw [direction_affineSpan,vectorSpan_def,AffineSubspace.direction_top] at he'
      exact he'
    intro y
    obtain ⟨v,hv,hy⟩ := Submodule.mem_map.mp (Submodule.eq_top_iff'.mp he y)
    exact ⟨⟨v,hv⟩,hy⟩

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace E] [BorelSpace E] in
theorem axes_iff (G : Generators K L) (u : X) (π : X →L[ℝ] E) :
    Nonempty (G.Axes u π) ↔ InjOn π (face K u) ∧ (interior (π '' face K u)).Nonempty := by
  constructor
  · rintro ⟨C⟩
    have hi := C.unique (G.positive zero_le_one le_rfl (by norm_num))
    rw [G.first_body] at hi
    exact ⟨hi,C.originals.1.full⟩
  · rintro ⟨hi,hn⟩
    have hw := G.window (G.positive zero_le_one le_rfl (by norm_num))
    rw [G.first_body] at hw
    have hb := bijective hw.toSolid hi hn
    rw [(G.original u).1] at hb
    exact Generators.axes_of_bijective hb

theorem axes (G : Generators K L) (π : X →L[ℝ] E) :
    MeasurableSet {u : X | ‖u‖ = 1 ∧ Nonempty (G.Axes u π)} := by
  have hw := G.window (G.positive zero_le_one le_rfl (by norm_num))
  rw [G.first_body] at hw
  have he := (one_to_one hw.toSolid π).inter (full hw.toSolid π)
  convert he using 1
  ext u
  simp only [mem_ofPred_eq,mem_inter_iff,axes_iff]
  tauto

end FaceBorel

end Sections
end Paper
end
