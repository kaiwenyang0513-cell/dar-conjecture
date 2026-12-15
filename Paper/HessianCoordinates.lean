module

public import Paper.GradientLocality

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

/-! ## Coefficients of the section Hessian in an orthonormal frame -/

namespace Coef

variable (b : OrthonormalBasis I ℝ Y)
omit [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]

def mat (T : Y →L[ℝ] Y) :=
  LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap

theorem entry (T : Y →L[ℝ] Y) (i j : I) :
    mat b T i j = ⟪b i,T (b j)⟫ := by
  rw [mat,LinearMap.toMatrix_apply,b.coe_toBasis_repr_apply,b.repr_apply_apply]
  rfl

theorem mul (T : Y →L[ℝ] Y) (x : Y) :
    mat b T *ᵥ (b.repr x).ofLp = (b.repr (T x)).ofLp := by
  simpa only [b.coe_toBasis_repr] using!
    LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis T.toLinearMap x

theorem quadratic (T : Y →L[ℝ] Y) (x : Y) :
    Compound.eval (mat b T) (b.repr x).ofLp = ⟪T x,x⟫ := by
  rw [Compound.eval,mul,← b.repr.inner_map_map (T x) x,
    EuclideanSpace.inner_eq_star_dotProduct,star_trivial]

theorem continuous (b : OrthonormalBasis I ℝ Y) : Continuous (mat b) := by
  apply continuous_matrix
  intro i j
  simp only [entry]
  exact continuous_const.inner (continuous_id.clm_apply continuous_const)

theorem minor_cont (i j : Idx I p) :
    Continuous (fun T => Compound.lift p (mat b T) i j) :=
  ((continuous b).matrix_submatrix (pick i) (pick j)).matrix_det

theorem positive {T : Y →L[ℝ] Y} (hs : ∀ x y, ⟪T x,y⟫ = ⟪T y,x⟫)
    (hp : ∀ x, 0 ≤ ⟪T x,x⟫) : (mat b T).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · rw [isHermitian_iff_isSymm]
    ext i j
    rw [transpose_apply,entry,entry,real_inner_comm (T _),real_inner_comm (T _)]
    exact hs _ _
  intro z
  rw [star_trivial]
  obtain ⟨x,hx⟩ := b.repr.surjective (toLp 2 z)
  have he := (quadratic b T x).symm
  rw [hx] at he
  exact (hp x).trans_eq he

end Coef

end Sections
end Paper
end
