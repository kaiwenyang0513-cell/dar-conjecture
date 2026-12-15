module

public import Paper.MinimalLimit

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Compound
open Matrix Metric Bochner Module
open scoped Matrix.Norms.Operator MatrixOrder ContDiff
variable {I J : Type*} [Fintype I] [Fintype J] {p : ℕ} {c C : ℝ}
    {A B M : Matrix I I ℝ} {v w : I → ℝ}

/-! ## Borel measurability of the inverse on the image -/

variable [DecidableEq I] {X : Type*} [MeasurableSpace X] {F : X → Matrix I I ℝ}
    {b : X → I → ℝ}

theorem inverse_entry (h : ∀ i j, Measurable fun x => F x i j) (i j : I) :
    Measurable fun x => (F x)⁻¹ i j := by
  have hc : Continuous fun A : I → I → ℝ => Matrix.of A :=
    continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
  have hm : Measurable fun x : X => fun r s => F x r s :=
    Measurable.of_eval fun r => Measurable.of_eval fun s => h r s
  have hd : Measurable fun x => (F x).det := hc.matrix_det.measurable.comp hm
  have he : Continuous (fun A : I → I → ℝ => (Matrix.of A).adjugate i j) :=
    hc.matrix_adjugate.matrix_elem _ _
  have ha : Measurable fun x => (F x).adjugate i j := he.measurable.comp hm
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  exact hd.inv.mul ha

theorem solve_meas (h : ∀ i j, Measurable fun x => F x i j) (hb : Measurable b) :
    Measurable fun x => leastSolve (F x) (b x) := by
  apply Measurable.of_eval
  intro i
  refine Measurable.limsup (f:=fun n x => regularSolve (F x) (b x) n i) ?_
  intro n
  let A := fun x => F x + Blur.radius n • (1 : Matrix I I ℝ)
  have hm (r s) : Measurable fun x => A x r s := (h r s).add measurable_const
  exact Finset.measurable_fun_sum Finset.univ fun j _ =>
    (inverse_entry hm i j).mul ((measurable_pi_apply j).comp hb)

end Compound
end Paper
end
