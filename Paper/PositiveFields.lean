module

public import Paper.DensityField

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

open Homogeneous
variable {J R S Z : Type*} [Fintype J] [DecidableEq J] [Fintype R]
    [MeasurableSpace Z] {ν : Measure Z} {V W : Set Z}
    {A B : Z → Matrix R R ℝ} {F G : Set Z → Matrix R R ℝ} {q : ℕ}

/-! ## Positive matrix measures have positive semidefinite densities

Test on a countable dense family and pass to all test vectors only
after removing the exceptional labels. -/

namespace Field

theorem positive (h : Field ν V F A) (hv : MeasurableSet V)
    (hp : ∀ T ⊆ V, MeasurableSet T → (F T).PosSemidef) :
    ∀ᵐ z ∂ν.restrict V, (A z).PosSemidef := by
  have hs (i j : R) : (fun z => A z j i) =ᵐ[ν.restrict V] fun z => A z i j := by
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (h.entries j i).integrableOn
      (h.entries i j).integrableOn
    intro T ht _
    rw [Measure.restrict_restrict ht,← h.eq _ inter_subset_right (ht.inter hv),
      ← h.eq _ inter_subset_right (ht.inter hv)]
    exact congrFun (congrFun (isHermitian_iff_isSymm.mp
      (hp _ inter_subset_right (ht.inter hv)).isHermitian) i) j
  obtain ⟨a,ha⟩ := TopologicalSpace.exists_dense_seq (R → ℝ)
  have ht (n : ℕ) : ∀ᵐ z ∂ν.restrict V, 0 ≤ Compound.eval (A z) (a n) := by
    apply ae_nonneg_of_forall_setIntegral_nonneg (h.entries.test (a n)).integrableOn
    intro T hm _
    rw [Measure.restrict_restrict hm,← h.test inter_subset_right (hm.inter hv)]
    exact eval_nonneg (hp _ inter_subset_right (hm.inter hv)) _
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hs i),ae_all_iff.mpr ht] with z hz he
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact isHermitian_iff_isSymm.mpr (Matrix.ext fun i j => hz i j)
  intro v
  rw [star_trivial,← Compound.eval]
  apply ha.induction_on (p:=fun w => 0 ≤ Compound.eval (A z) w) v _ he
  exact isClosed_le continuous_const (continuous_id.dotProduct
    (continuous_const.matrix_mulVec continuous_id))

end Field

end Sections
end Paper
end
