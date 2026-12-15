module

public import Paper.RadiiMatrix
public import Mathlib.MeasureTheory.Function.Jacobian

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

namespace Upper
variable (H : Upper X Y) (b : OrthonormalBasis I ℝ Y)
omit [MeasurableSpace X] [BorelSpace X]

open TopologicalSpace
variable {A : ℕ → NonemptyCompacts X} {U₀ : NonemptyCompacts X} {S T : Set Y}
    {f : Y → ℝ}

open Homogeneous
variable {n : ℕ} [NeZero n] {V : Set X → Prop}

/-! ## The slope change of variables and the complementary exterior power -/

theorem smooth_tested (hd : SmoothBody D) (he : p+m = Fintype.card I)
    (f : Y → ℝ) (i j : Idx I p) :
    H.tested b D p f i j = ∫ w, f w * cofactor he (H.radiusMatrix b D w) i j := by
  have hu : H.inverseSlope D '' univ = H.base D := by
    rw [image_univ,H.inverse_range hd]
  rw [tested,Matrix.of_apply,← hu,
    integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
      (fun w _ => (H.radii_deriv hd w).hasFDerivWithinAt) (H.inverse_injective hd).injOn,
    setIntegral_univ]
  apply integral_congr_ae
  filter_upwards with w
  rw [H.radii_det b hd,(H.inverse_mem hd _).2,H.inverse_density b hd,
    cofactor_eq he (H.radii_positive b hd w),Matrix.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem smooth_top : H.TestTop b SmoothBody := by
  intro D hd f _ _
  let he : Fintype.card I + 0 = Fintype.card I := rfl
  have hc (A : Matrix I I ℝ) : cofactor he A = 1 := by
    have hu : lift 0 A = lift 0 (1 : Matrix I I ℝ) := by
      ext i j
      rw [Compound.entry,Compound.entry,det_isEmpty,det_isEmpty]
    rw [cofactor,hu,Compound.one,Matrix.mul_one,hodge_orthogonal]
  ext i j
  rw [H.smooth_tested b hd he]
  simp_rw [hc]
  rw [integral_mul_const,Matrix.smul_apply,smul_eq_mul]

theorem top_degree (hv : DenseClass (SmoothBody (X:=X))) (hd : Rounded D)
    (ho : MeasurableSet O) (hO : Bornology.IsBounded O) :
    H.sectionMatrix b D (Fintype.card I) O = volume.real O • 1 :=
  H.top_transfer b hv (H.smooth_top b) hd ho hO

end Upper

end Sections
end Paper
end
