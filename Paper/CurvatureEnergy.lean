module

public import Paper.ShapeEstimate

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

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {α : Y → Idx J p → ℝ} {β : X → Idx I p → ℝ} {γ : ℝ}

/-! ## A bounded angular form has finite energy -/

omit [LinearOrder J] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [Nontrivial Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] in
theorem matrix_bound {C : ℝ} {M : Matrix J J ℝ} (hm : ∀ i j, ‖M i j‖ ≤ C) (hc : 0 ≤ C)
    (v : J → ℝ) : Compound.eval M v ≤ (Fintype.card J : ℝ)^2 * C * ‖v‖^2 := by
  simp only [Compound.eval,dotProduct,mulVec,Finset.mul_sum]
  apply le_trans (b:=∑ _i : J, ∑ _j : J, ‖v‖ * (C * ‖v‖))
  · apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul]
    exact mul_le_mul (norm_le_pi_norm v i)
      (mul_le_mul (hm i j) (norm_le_pi_norm v j) (abs_nonneg _) hc) (by positivity) (norm_nonneg _)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [FiniteDimensional ℝ X] in
theorem curvature_energy (hd : Window D) (hp : Padded D a) (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ∀ v : Idx J p → ℝ,
      Compound.energy (R.curvature d D x) v ≤ C * ‖v‖^2 := by
  obtain ⟨B,hB,h⟩ := bounded_minors (I:=J) p (1/a)
  let m := (Fintype.card (Idx J p) : ℝ)
  refine ⟨m^2*B+1,by positivity,fun x v => ?_⟩
  have hh (i j : J) : ‖R.curvature d D x i j‖ ≤ 1/a := by
    rw [curvature,Coef.entry,Real.norm_eq_abs]
    apply (abs_real_inner_le_norm _ _).trans
    rw [d.norm_eq_one,one_mul]
    simpa only [d.norm_eq_one] using RegularGauge.curvature_bound hd hp
      (R.normal_unit hd x) (R.ray_face hd x) (d j)
  exact (matrix_bound (h _ hh) hB.le v).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _))

end NormalChart
end Paper
end
