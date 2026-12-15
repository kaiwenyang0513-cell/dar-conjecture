module

public import Paper.NormalPartition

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

/-! ## The slice over a projected face point -/

def place (z : Rn k) (y : Vertical (Rn m)) := C.A.emb z + C.slice.emb y
def cut (D : Set X) (z : Rn k) := C.place z ⁻¹' D

def sectionBody (G : Generators K L) (p : Param k) :=
  C.cut (G.body p.1 p.2.1) p.2.2

omit [FiniteDimensional ℝ X] in
theorem begin_coord (y : Vertical (Rn m)) : C.A.proj (C.slice.emb y) = 0 := by
  change C.A.proj (C.B.emb y.ofLp.1 + y.ofLp.2 • C.e) = 0
  rw [map_add,C.perp,map_smul,C.normalA.perp,smul_zero,add_zero]

omit [FiniteDimensional ℝ X] in
theorem end_coord (z : Rn k) : C.slice.proj (C.A.emb z) = 0 := by
  apply ext_inner_left ℝ
  intro y
  rw [C.slice.adj,real_inner_comm,← C.A.adj,C.begin_coord,inner_zero_right,inner_zero_right]

omit [FiniteDimensional ℝ X] in
theorem proj_place (z : Rn k) (y : Vertical (Rn m)) : C.A.proj (C.place z y) = z := by
  rw [place,map_add,C.begin_coord,C.A.retract,add_zero]

omit [FiniteDimensional ℝ X] in
theorem slice_place (z : Rn k) (y : Vertical (Rn m)) : C.slice.proj (C.place z y) = y := by
  rw [place,map_add,C.end_coord,C.slice.retract,zero_add]

theorem place_slice (hx : C.project x = a₀) : C.place a₀ (C.slice.proj x) = x := by
  subst a₀
  exact C.decompose x

omit [FiniteDimensional ℝ X] in
theorem place_cont (z : Rn k) : Continuous (C.place z) :=
  continuous_const.add C.slice.emb.continuous

theorem cut_eq (D : Set X) (z : Rn k) :
    C.cut D z = C.slice.proj '' (D ∩ C.project ⁻¹' {z}) := by
  ext y
  constructor
  · intro hy
    exact ⟨C.place z y,⟨hy,C.proj_place _ _⟩,C.slice_place _ _⟩
  · rintro ⟨x,⟨hx,hz⟩,rfl⟩
    change C.place z (C.slice.proj x) ∈ D
    rwa [C.place_slice (show C.project x = z from hz)]

theorem compact (hd : IsCompact D) (z : Rn k) : IsCompact (C.cut D z) := by
  rw [C.cut_eq]
  exact (hd.inter_right (isClosed_singleton.preimage C.project.continuous)).image
    C.slice.proj.continuous_of_finiteDimensional

omit [FiniteDimensional ℝ X] in
theorem convex (hd : Convex ℝ D) (z : Rn k) : Convex ℝ (C.cut D z) := by
  intro x hx y hy a b ha hb he
  have hh := hd (show C.place z x ∈ D from hx) (show C.place z y ∈ D from hy) ha hb he
  change C.place z (a • x + b • y) ∈ D
  simpa only [place,smul_add,add_add_add_comm (a • C.A.emb z),← add_smul,he,
    one_smul,map_add,map_smul] using hh

end Split

end Coordinate

end Sections
end Paper
end
