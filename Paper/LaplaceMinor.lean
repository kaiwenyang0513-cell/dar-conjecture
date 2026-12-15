module

public import Paper.WeakTests

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped Pointwise RealInnerProductSpace ContDiff NNReal
noncomputable section
namespace Paper
namespace Minors

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    {n m : ℕ} {f g ψ : X → ℝ} {x v w : X} {C : ℝ≥0}

open ContinuousLinearMap
open scoped Convolution

variable [HasContDiffBump X]

variable {F : Fin (n+1) → X → ℝ} {L : Fin (n+1) → ℝ≥0} (V : Fin (n+1) → X)

/-! ## Laplace expansion along the test row lowers the degree -/

def rest (F : Fin (n+1) → X → ℝ) (i : Fin n) := F i.succ
def drop (j : Fin (n+1)) (i : Fin n) := V (j.succAbove i)
def testRow (ψ : X → ℝ) (j : Fin (n+1)) (x : X) := (-1:ℝ)^j.val * dir ψ (V j) x

section
omit [HasContDiffBump X] [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]

theorem row_cont (hψ : ContDiff ℝ ∞ ψ) (j : Fin (n+1)) :
    Continuous (testRow V ψ j) :=
  continuous_const.mul (smooth_partial hψ _).continuous

theorem row_compact (hc : HasCompactSupport ψ) (j : Fin (n+1)) :
    HasCompactSupport (testRow V ψ j) :=
  (compact_partial hc (V j)).mul_left (f:=fun _ => (-1:ℝ)^j.val)

theorem expand (F : Fin (n+1) → X → ℝ) (ψ : X → ℝ) (x : X) :
    F 0 x * minor (replaceFirst F ψ) V x =
      ∑ j, (F 0 x * testRow V ψ j x) * minor (rest F) (drop V j) x := by
  rw [minor,Matrix.det_succ_row_zero,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : (jac (replaceFirst F ψ) V x).submatrix Fin.succ j.succAbove =
      jac (rest F) (drop V j) x := by
    ext i l
    simp only [Matrix.submatrix_apply,jac,Matrix.of_apply,replaceFirst,Fin.cons_succ,rest,drop]
  rw [he,← mul_assoc]
  rfl

end

theorem stokes_expansion (h : ∀ i, LipschitzWith (L i) (F i))
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    (∫ x, ψ x * minor F V x ∂μ) =
      - ∑ j, ∫ x, (F 0 x * testRow V ψ j x) * minor (rest F) (drop V j) x ∂μ := by
  rw [stokes V h hψ hc]
  simp_rw [expand V F ψ]
  rw [integral_finsetSum]
  intro j _
  apply test_integrable (L:=fun i => L i.succ) (fun i => h i.succ)
  exact ((h 0).continuous.mul (row_cont V hψ j)).integrable_of_hasCompactSupport
    (row_compact V hc j).mul_left

end Minors
end Paper
end
