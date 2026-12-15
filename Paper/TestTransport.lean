module

public import Paper.InverseJetLimit

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

open ConvexVol.Radial Metric SupportSets CutFamily
open scoped ContDiff
open Sections Sections.SmoothBody Matrix Module
open scoped Matrix.Norms.Operator MatrixOrder
namespace NormalChart
variable {X Y I : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [LinearOrder I] [Fintype I]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] {K L D : Set Y} {i j : I} {x v : X}
    {s t r : ℝ} {z : ℝ × X} {u w : Y}
variable {N : NormalChart X Y I}

open WithLp
variable {R : NormalChart X Y I} {a b c : ℝ} {p : ℕ} {A U : Set X} {y : Y}

variable (R : NormalChart X Y I)

variable [Nontrivial Y]

open Equality Compound Sweep
variable {T M : ℝ}

open Sections.Coordinate
variable {J : Type*} [LinearOrder J] [Fintype J] (d : OrthonormalBasis J ℝ Y)
    {β α : Y → Idx J p → ℝ}

variable {ψ : ℝ → ℝ}

/-! ## The transpose operator transporting a spatial test to the sweep -/

def transportOp (p : ℕ) (F : (ℝ × X) →L[ℝ] Y) :
    (Idx I p → ℝ) →L[ℝ] (Idx J p → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (lift p
    (coord R.e.toBasis d.toBasis (F.comp (ContinuousLinearMap.inr ℝ ℝ X)))))

def testOp (K L : Set Y) (p : ℕ) (ψ : ℝ → ℝ) (y : Y) :=
  (ψ (time K L y) / R.jac (R.inverseJet K L y)) • R.transportOp d p (R.inverseJet K L y)

omit [Nontrivial Y] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem transport_cont (p : ℕ) : Continuous (R.transportOp d p) := by
  let A : Matrix (Idx J p) (Idx I p) ℝ ≃ₗ[ℝ] ((Idx I p → ℝ) →L[ℝ] (Idx J p → ℝ)) :=
    Matrix.toLin'.trans LinearMap.toContinuousLinearMap
  have hc : Continuous A := A.toLinearMap.continuous_of_finiteDimensional
  apply hc.comp
  apply continuous_matrix
  intro i j
  exact ((continuous_matrix fun r s => coord_cont R.e.toBasis d.toBasis r s).matrix_submatrix
    (pick i) (pick j)).matrix_det.comp (continuous_id.clm_comp continuous_const)

namespace Track
variable {R} (h : R.Track K L T)
include h

theorem test_cont (p : ℕ) (hψ : Continuous ψ) (hy : y ∈ Sweep.region K L T) :
    ContinuousAt (R.testOp d K L p ψ) y := by
  have ht : ContinuousAt (time K L) y := (h.smooth hy).continuousAt.fst
  have hi := h.jet_cont hy
  exact ((hψ.continuousAt.comp ht).div (R.jac_continuous.continuousAt.comp hi)
    (h.jet_pos hy).ne').smul ((R.transport_cont d p).continuousAt.comp hi)

theorem transport_test (hz : z ∈ R.radialSlab K L T) (ψ : ℝ → ℝ) (β : Y → Idx J p → ℝ)
    (g : Idx I p → ℝ) :
    R.jac (fderiv ℝ (R.path K L) z) *
        (β (R.path K L z) ⬝ᵥ R.testOp d K L p ψ (R.path K L z) g) =
    ψ z.1 * (R.spatialPull d (blend K L z.1) β z.2 ⬝ᵥ g) := by
  have hp := h.jet_pos (h.into hz)
  rw [h.jet_path hz] at hp
  have he : (fderiv ℝ (R.path K L) z).comp (ContinuousLinearMap.inr ℝ ℝ X) =
      fderiv ℝ (R.ray (blend K L z.1)) z.2 :=
    ContinuousLinearMap.ext (h.fixed_deriv hz)
  rw [testOp,h.time_path hz,h.jet_path hz,_root_.smul_apply,dotProduct_smul,smul_eq_mul,
    ← mul_assoc,mul_div_cancel₀ _ hp.ne',transportOp,he]
  change _ * (_ ⬝ᵥ (lift p _) *ᵥ g) = _
  rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose]
  rfl

end Track

end NormalChart
end Paper
end
