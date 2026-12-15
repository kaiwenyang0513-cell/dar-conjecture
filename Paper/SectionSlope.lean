module

public import Paper.VerticalSlice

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

/-! ## Supporting a slice by the last slope coordinates -/

def slope (u : X) := ⟪u,C.e⟫⁻¹ • C.B.proj u

def vertical (w : Rn m) : Vertical (Rn m) := toLp 2 (w,(1:ℝ))

omit [FiniteDimensional ℝ X] in
theorem slope_eq (hu : 0 < ⟪u,C.e⟫) :
    C.slice.proj u = ⟪u,C.e⟫ • vertical (C.slope u) := by
  change toLp 2 (C.B.proj u,⟪C.e,u⟫) =
    toLp 2 (⟪u,C.e⟫ • (⟪u,C.e⟫⁻¹ • C.B.proj u),⟪u,C.e⟫ * 1)
  rw [smul_inv_smul₀ hu.ne',real_inner_comm C.e u,mul_one]

omit [FiniteDimensional ℝ X] in
theorem support_eq (hu : 0 < ⟪u,C.e⟫) (z : Rn k) (y : Vertical (Rn m)) :
    ⟪u,C.place z y⟫ = ⟪u,C.A.emb z⟫ + ⟪u,C.e⟫ * ⟪vertical (C.slope u),y⟫ := by
  rw [place,inner_add_right,real_inner_comm (C.slice.emb y) u,← C.slice.adj,C.slope_eq hu,
    real_inner_smul_right,real_inner_comm (vertical (C.slope u)) y]

omit [FiniteDimensional ℝ X] in
theorem section_max (hd : Solid D) (hu : 0 < ⟪u,C.e⟫)
    (hx : C.place a₀ y₀ ∈ face D u) (y : Vertical (Rn m)) (hy : y ∈ C.cut D a₀) :
    ⟪vertical (C.slope u),y⟫ ≤ ⟪vertical (C.slope u),y₀⟫ := by
  have hh := hd.le u (show C.place a₀ y ∈ D from hy)
  rw [← hx.2,C.support_eq hu,C.support_eq hu] at hh
  exact le_of_mul_le_mul_left (le_of_add_le_add_left hh) hu

omit [FiniteDimensional ℝ X] in
theorem lift_max (hd : Solid D) (hu : 0 < ⟪u,C.e⟫)
    (hx : C.place a₀ y₀ ∈ face D u) {y : Vertical (Rn m)} (hy : y ∈ C.cut D a₀)
    (he : ⟪vertical (C.slope u),y₀⟫ ≤ ⟪vertical (C.slope u),y⟫) :
    C.place a₀ y ∈ face D u := by
  refine ⟨hy,le_antisymm (hd.le _ hy) ?_⟩
  rw [← hx.2,C.support_eq hu,C.support_eq hu]
  exact add_le_add_right (mul_le_mul_of_nonneg_left he hu.le) _

theorem prescribed_point (h : G.inside p.1 p.2.1) (A : G.Axes u C.project)
    (hz : p.2.2 ∈ G.closedFace u C.project p.1 p.2.1) :
    C.place p.2.2 (C.slice.proj (A.lift p)) ∈ face (G.body p.1 p.2.1) u := by
  rw [C.place_slice (A.projection p.1 p.2.1 p.2.2)]
  exact A.lift_face h hz

end Split

end Coordinate

end Sections
end Paper
end
