module

public import Paper.TangentialCost

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Compound

variable {I J K : Type*} [LinearOrder I] [LinearOrder J] [LinearOrder K]
    [Fintype I] [Fintype J] [Fintype K] {p : ℕ}

open DeRham MeasureTheory
open scoped ENNReal MatrixOrder

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (b : Basis I ℝ X) (c : Basis J ℝ Y) (d : Basis K ℝ Z)

/-! ## Coordinates for pullbacks through Lipschitz maps -/

def coord (L : X →L[ℝ] Y) := LinearMap.toMatrix b c L.toLinearMap

omit [LinearOrder J] in
theorem coord_apply (L : X →L[ℝ] Y) (j : J) (i : I) :
    coord b c L j i = c.repr (L (b i)) j := by
  rw [coord,LinearMap.toMatrix_apply]
  rfl

omit [LinearOrder K] in
theorem coord_comp (L : Y →L[ℝ] Z) (M : X →L[ℝ] Y) :
    coord b d (L.comp M) = coord c d L * coord b c M := by
  rw [coord,coord,coord,← LinearMap.toMatrix_comp]
  rfl

theorem coord_id : coord b b (ContinuousLinearMap.id ℝ X) = 1 :=
  LinearMap.toMatrix_id b

omit [LinearOrder J] in
theorem coord_cont (j : J) (i : I) : Continuous (fun L : X →L[ℝ] Y => coord b c L j i) := by
  have : FiniteDimensional ℝ Y := Module.Finite.of_basis c
  exact (c.coord j).continuous_of_finiteDimensional.comp (continuous_id.clm_apply continuous_const)

def pullVector (L : X →L[ℝ] Y) (w : Idx J p → ℝ) := (lift p (coord b c L))ᵀ *ᵥ w

theorem pull_comp (L : Y →L[ℝ] Z) (M : X →L[ℝ] Y) (w : Idx K p → ℝ) :
    pullVector b d (L.comp M) w = pullVector b c M (pullVector c d L w) := by
  rw [pullVector,pullVector,pullVector,coord_comp b c,mul,transpose_mul,Matrix.mulVec_mulVec]

theorem pull_id (w : Idx I p → ℝ) : pullVector b b (ContinuousLinearMap.id ℝ X) w = w := by
  rw [pullVector,coord_id,one,transpose_one,one_mulVec]

theorem pull_coeff [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (L : X →L[ℝ] Y) (α : Form Y p) :
    Bochner.coefficients b p (α.compContinuousLinearMap L) =
      pullVector b c L (Bochner.coefficients c p α) :=
  Bochner.coefficients_pull b c L α

def pullField (f : X → Y) (A : Y → Idx J p → ℝ) (x : X) :=
  pullVector b c (fderiv ℝ f x) (A (f x))

theorem pullField_comp {f : X → Y} {g : Y → Z} {x : X}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x)) (A : Z → Idx K p → ℝ) :
    pullField b d (g ∘ f) A x = pullField b c f (pullField c d g A) x := by
  rw [pullField,pullField,pullField,fderiv_comp x hg hf,pull_comp b c,Function.comp_apply]

theorem measurable_pullVector {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace (X →L[ℝ] Y)] [BorelSpace (X →L[ℝ] Y)]
    {L : Ω → X →L[ℝ] Y} {a : Ω → Idx J p → ℝ} (h : Measurable L) (ha : Measurable a) :
    Measurable (fun z => pullVector b c (L z) (a z)) := by
  apply Measurable.of_eval
  intro i
  simp only [pullVector,mulVec,dotProduct,transpose_apply]
  exact Finset.measurable_fun_sum _ fun j _ =>
    (measurable_lift (M:=fun z => coord b c (L z))
      (fun r s => (coord_cont b c r s).measurable.comp h) p j i).mul
        ((measurable_pi_apply j).comp ha)

end Compound
end Paper
end
