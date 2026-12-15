module

public import Paper.BoundedTrials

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

open Compound Sections.Coordinate
variable {J : Type*} [LinearOrder J] [Fintype J] (d : OrthonormalBasis J ℝ Y)

/-! ## Uniform bounds for pulling back ambient coefficients -/

omit [Nontrivial Y]

theorem pull_bound (C : ℝ) (p : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ L : X →L[ℝ] Y, ‖L‖ ≤ C → ∀ v : Idx J p → ℝ,
      ‖pullVector R.e.toBasis d.toBasis L v‖ ≤ B * ‖v‖ := by
  have hs := (isCompact_closedBall (0:X →L[ℝ] Y) C).prod
    (isCompact_sphere (0:Idx J p → ℝ) 1)
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn
    (continuous_pullVector (p:=p) R.e.toBasis d.toBasis).continuousOn
  refine ⟨|B|+1,by positivity,fun L hL v => ?_⟩
  by_cases hv : v = 0
  · simp [hv,pullVector]
  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := norm_smul_inv_norm (𝕜:=ℝ) hv
  have ht := hB (L,w) ⟨mem_closedBall_zero_iff.mpr hL,mem_sphere_zero_iff_norm.mpr hw⟩
  have he : ‖v‖ • w = v := smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) _
  conv_lhs => rw [← he,pullVector,mulVec_smul,norm_smul,norm_norm]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (ht.trans ((le_abs_self _).trans
    (le_add_of_nonneg_right zero_le_one))) (norm_nonneg _)

open DeRham
def ambientField (d : OrthonormalBasis J ℝ Y) (ξ : Smooth Y p) (y : Y) :=
  Bochner.coefficients d.toBasis p (ξ.val y)

omit [FiniteDimensional ℝ X] in
theorem ambient_cont (ξ : Smooth Y p) : Continuous (ambientField d ξ) :=
  (Bochner.coefficients d.toBasis p).continuous.comp (DeRham.smooth ξ).continuous

theorem radial_smooth_field [Nontrivial Y] (hd : Window D) (hs : SmoothBody D) (ξ : Smooth Y p) :
    R.field (pull (R.normal D) (R.normal_smooth hd hs) ξ) =
      R.radialPull d D (ambientField d ξ) := by
  ext x
  exact congrFun (Compound.pull_coeff R.e.toBasis d.toBasis (fderiv ℝ (R.normal D) x)
    (ξ.val (R.normal D x))) _

end NormalChart
end Paper
end
