module

public import Paper.HessianCoordinates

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

open WithLp Module
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {b₀ c₀ z₀ : Y} {v : X} {t : ℝ}

open Matrix Compound
open scoped MatrixOrder
variable {I : Type*} [LinearOrder I] [Fintype I] {p m : ℕ}
    {O : Set Y}

/-! ## Congruence in orthonormal coordinates -/

namespace Coef

variable {J : Type*} (b : OrthonormalBasis I ℝ Y)
omit [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]

def columns (f : J → Y) : Matrix I J ℝ :=
  Matrix.of fun i j => (b.repr (f j)).ofLp i

theorem product_entry (f : J → Y) (A : Y →L[ℝ] Y) (i j : J) :
    ((columns b f)ᵀ * mat b A * columns b f) i j = ⟪A (f j),f i⟫ := by
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  change (b.repr (f i)).ofLp ⬝ᵥ mat b A *ᵥ (b.repr (f j)).ofLp = _
  rw [mul,← b.repr.inner_map_map (A _),EuclideanSpace.inner_eq_star_dotProduct,star_trivial]

omit [LinearOrder I] in
theorem continuous_columns {Z : Type*} [TopologicalSpace Z] {f : Z → J → Y}
    (h : ∀ j, Continuous fun z => f z j) : Continuous fun z => columns b (f z) := by
  apply continuous_matrix
  intro i j
  exact (PiLp.continuous_apply 2 _ i).comp (b.repr.continuous.comp (h j))

end Coef

end Sections
end Paper
end
