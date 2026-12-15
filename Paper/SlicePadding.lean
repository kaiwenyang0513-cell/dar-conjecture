module

public import Paper.UniformDisks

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

namespace Coordinate
open WithLp Compound DirectionsLemma
variable {k m n : ℕ} {v : Fin k → X} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y]
omit [MeasurableSpace X] [BorelSpace X]

namespace Split
variable {G : Generators K L} (C : Split X k m)
variable {w : Rn m} {p : Param k} {a₀ : Rn k} {y₀ : Vertical (Rn m)}

/-! ## The sections in the closed projected faces have ball summands -/

theorem cut_padded (hd : Window D) (ha : Padded D a) (hm : C.Meets D a₀) :
    ∃ r, Padded (C.cut D a₀) r := by
  have : Nontrivial X := ⟨C.e,0,norm_ne_zero_iff.mp (C.normalA.unit.trans_ne one_ne_zero)⟩
  obtain ⟨δ,hδ,hl⟩ := C.lower hd.toSolid hm
  have h := mul_pos ha.1 hδ
  refine ⟨a*δ,padded_of_centers (C.solid hd.toSolid hm) h ?_⟩
  intro y hy
  obtain ⟨u,hu,he⟩ := Gauge.exposed hd (C.full_boundary hd.toSolid hy)
  exact C.disk_center_mem hd.toSolid ha hu he h
    (mul_le_mul_of_nonneg_left (hl _ hu ⟨C.place a₀ y,he,C.proj_place a₀ y⟩) ha.1.le)

theorem section_regular (h : G.inside p.1 p.2.1) (hu : ‖u‖ = 1)
    (he : 0 < ⟪u,C.e⟫) (hz : p.2.2 ∈ G.closedFace u C.project p.1 p.2.1) :
    Solid (C.sectionBody G p) ∧ ∃ r, Padded (C.sectionBody G p) r := by
  have hm := C.meets (p:=p) h hu he hz
  obtain ⟨a,ha⟩ := G.padded h
  exact ⟨C.solid (G.window h).toSolid hm,C.cut_padded (G.window h) ha hm⟩

theorem singleton_face (h : G.inside p.1 p.2.1) (hu : ‖u‖ = 1)
    (he : 0 < ⟪u,C.e⟫) (hz : p.2.2 ∈ G.closedFace u C.project p.1 p.2.1)
    (A : G.Axes u C.project) :
    face (C.sectionBody G p) (vertical (C.slope u)) = {C.slice.proj (A.lift p)} := by
  have hd := (G.window h).toSolid
  have hx := C.prescribed_point (p:=p) h A hz
  have hs := (C.section_regular (p:=p) h hu he hz).1
  have hy : C.slice.proj (A.lift p) ∈ C.sectionBody G p := hx.1
  ext y
  constructor
  · intro hY
    have hi := C.lift_max hd he hx (y:=y) hY.1 ((hs.le _ hy).trans_eq hY.2.symm)
    have hq := A.unique h hi hx ((C.proj_place _ _).trans (C.proj_place _ _).symm)
    have hv := congrArg C.slice.proj hq
    rwa [C.slice_place,C.slice_place] at hv
  · rintro rfl
    refine ⟨hy,le_antisymm (hs.le _ hy) ?_⟩
    obtain ⟨z,hm,hz⟩ := hs.attains (vertical (C.slope u))
    rw [← hz]
    exact C.section_max hd he hx z hm

end Split

end Coordinate

end Sections
end Paper
end
