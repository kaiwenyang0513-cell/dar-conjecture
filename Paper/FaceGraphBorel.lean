module

public import Paper.ProjectedInteriors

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

/-! ## Borel tests for an exposed face and its projected interior -/

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] in
theorem compact (hd : Solid D) (π : X →L[ℝ] E) :
    IsCompact {p : X × E | ‖p.1‖ = 1 ∧ p.2 ∈ π '' face D p.1} := by
  let f (z : X × X) := (z.1, π z.2)
  have he : {p : X × E | ‖p.1‖ = 1 ∧ p.2 ∈ π '' face D p.1} =
      f '' ((sphere (0:X) 1 ×ˢ D) ∩ {z | z.2 ∈ face D z.1}) := by
    ext ⟨u,y⟩
    constructor
    · rintro ⟨hu,x,hx,rfl⟩
      exact ⟨(u,x),⟨⟨mem_sphere_zero_iff_norm.mpr hu,hx.1⟩,hx⟩,rfl⟩
    · rintro ⟨⟨v,x⟩,⟨⟨hv,_⟩,hx⟩,h⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact ⟨mem_sphere_zero_iff_norm.mp hv,x,hx,rfl⟩
  rw [he]
  exact (((isCompact_sphere (0:X) 1).prod hd.compact).inter_right
    (Face.closed_graph hd)).image (by unfold f; fun_prop)

omit [FiniteDimensional ℝ E] in
theorem inside (hd : Solid D) (π : X →L[ℝ] E) :
    MeasurableSet {p : X × E | ‖p.1‖ = 1 ∧ p.2 ∈ interior (π '' face D p.1)} := by
  let C := {p : X × E | ‖p.1‖ = 1 ∧ p.2 ∈ π '' face D p.1}
  let h (w : E) (p : X × E) := (p.1,p.2+w)
  let B (n : ℕ) := ball (0:E) (1/((n:ℝ)+1))
  have he : {p : X × E | ‖p.1‖ = 1 ∧ p.2 ∈ interior (π '' face D p.1)} =
      ⋃ n, ⋂ w ∈ B n, h w ⁻¹' C := by
    ext ⟨u,z⟩
    constructor
    · rintro ⟨hu,hz⟩
      obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt hr
      refine mem_iUnion.mpr ⟨n,mem_iInter₂.mpr fun w hw => ⟨hu,hb ?_⟩⟩
      change z+w ∈ ball z r
      simpa [mem_ball] using (mem_ball.mp hw).trans hn
    · intro h₀
      obtain ⟨n,hn⟩ := mem_iUnion.mp h₀
      have hr : 0 < (1:ℝ)/(n+1) := by positivity
      refine ⟨(mem_iInter₂.mp hn 0 (mem_ball_self hr)).1,
        mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨_,hr,?_⟩)⟩
      intro y hy
      have hw : y-z ∈ B n := by simpa [B,mem_ball,dist_eq_norm] using hy
      have h' : z+(y-z) ∈ π '' face D u := (mem_iInter₂.mp hn _ hw).2
      simpa using h'
  rw [he]
  exact MeasurableSet.iUnion fun _ => IsClosed.measurableSet (isClosed_iInter fun w =>
    isClosed_iInter fun _ => (compact hd π).isClosed.preimage (by unfold h; fun_prop))

end FaceBorel

end Sections
end Paper
end
