module

public import Paper.SlopeLabel
public import Paper.DiskSection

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

/-! ## The section meets the interior even over a relative boundary point -/

def Meets (D : Set X) (z : Rn k) := ∃ y, C.place z y ∈ interior D

omit [FiniteDimensional ℝ X] in
theorem place_add (z : Rn k) (v w : Vertical (Rn m)) :
    C.place z (v+w) = C.place z v+C.slice.emb w := by rw [place,place,map_add,add_assoc]

theorem inner_projection (hd : Solid D) (hp : Padded D a) (hu : ‖u‖ = 1)
    (hx : x ∈ face D u) (hz : C.project x = a₀) (hv : C.slice.proj u ≠ 0) :
    C.Meets D a₀ := by
  refine ⟨C.slice.proj x + -(a • C.slice.proj u),?_⟩
  rw [C.place_add,C.place_slice hz]
  exact disk_center C.slice hd hp hu hx hv

omit [FiniteDimensional ℝ X] in
theorem slice_ne (hu : 0 < ⟪u,C.e⟫) : C.slice.proj u ≠ 0 := by
  intro he
  have hx : ⟪C.e,u⟫ = 0 := congrArg (fun v : Vertical (Rn m) => v.ofLp.2) he
  rw [real_inner_comm] at hx
  exact hu.ne' hx

theorem meets (h : G.inside p.1 p.2.1) (hu : ‖u‖ = 1) (he : 0 < ⟪u,C.e⟫)
    (hz : p.2.2 ∈ G.closedFace u C.project p.1 p.2.1) :
    C.Meets (G.body p.1 p.2.1) p.2.2 := by
  obtain ⟨x,hx,hz⟩ := hz
  obtain ⟨a,ha⟩ := G.padded h
  exact C.inner_projection (G.window h).toSolid ha hu hx hz (C.slice_ne he)

omit [FiniteDimensional ℝ X] in
theorem interior_cut {z : Rn k} {v : Vertical (Rn m)} (h : C.place z v ∈ interior D) :
    v ∈ interior (C.cut D z) :=
  interior_maximal (preimage_mono interior_subset)
    (isOpen_interior.preimage (C.place_cont z)) h

theorem solid (hd : Solid D) (hm : C.Meets D a₀) : Solid (C.cut D a₀) := by
  obtain ⟨y,hy⟩ := hm
  exact ⟨C.compact hd.compact a₀,C.convex hd.convex a₀,⟨y,C.interior_cut hy⟩⟩

theorem nonzero (hd : Solid D) (hm : C.Meets D a₀)
    (hu : ‖u‖ = 1) (hx : x ∈ face D u) (hz : C.project x = a₀) : C.slice.proj u ≠ 0 := by
  obtain ⟨y,hy⟩ := hm
  have hn := Gauge.interior_lt hd hy (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero))
  rw [← hx.2,← C.place_slice hz] at hn
  intro he
  simp only [place,inner_add_right,real_inner_comm (C.slice.emb _) u,← C.slice.adj,
    he,inner_zero_right,add_zero,lt_self_iff_false] at hn

end Split

end Coordinate

end Sections
end Paper
end
