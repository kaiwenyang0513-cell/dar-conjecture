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

/-! ## Integration of a field of real symmetric forms -/

namespace Forms

variable {J : Type*} [Fintype J] {Z : Type*} [MeasurableSpace Z]
    {ν : Measure Z} {A : Z → Matrix J J ℝ} {B : Matrix J J ℝ}

def SummableEntries (A : Z → Matrix J J ℝ) (ν : Measure Z) :=
  ∀ i j, Integrable (fun z => A z i j) ν

theorem SummableEntries.test (h : SummableEntries A ν) (v : J → ℝ) :
    Integrable (fun z => Compound.eval (A z) v) ν := by
  simp only [Compound.eval,Matrix.mulVec,dotProduct]
  exact integrable_finsetSum _ fun i _ =>
    (integrable_finsetSum _ fun j _ => (h i j).mul_const _).const_mul _

theorem quadratic (hi : SummableEntries A ν)
    (he : ∀ i j, B i j = ∫ z, A z i j ∂ν) (v : J → ℝ) :
    Compound.eval B v = ∫ z, Compound.eval (A z) v ∂ν := by
  simp only [Compound.eval,Matrix.mulVec,dotProduct]
  rw [integral_finsetSum _ (fun i _ =>
    (integrable_finsetSum _ fun j _ => (hi i j).mul_const (v j)).const_mul (v i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul,integral_finsetSum _ (fun j _ => (hi i j).mul_const (v j))]
  simp only [integral_mul_const,he]

theorem positive (hi : SummableEntries A ν) (hp : ∀ᵐ z ∂ν, (A z).PosSemidef)
    (he : ∀ i j, B i j = ∫ z, A z i j ∂ν) : B.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · rw [isHermitian_iff_isSymm]
    ext i j
    rw [transpose_apply,he,he]
    apply integral_congr_ae
    filter_upwards [hp] with z hz
    exact congrFun (congrFun (isHermitian_iff_isSymm.mp hz.isHermitian) i) j
  intro v
  rw [star_trivial,← Compound.eval,quadratic hi he]
  exact integral_nonneg_of_ae (hp.mono fun _ hz => eval_nonneg hz v)

end Forms

end Sections
end Paper
end
