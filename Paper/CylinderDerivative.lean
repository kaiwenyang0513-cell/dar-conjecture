module

public import Paper.CartesianForms

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace DeRham
open ContinuousAlternatingMap
open scoped ContDiff
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {p k : ℕ} {S U : Set X} {x y z : X}

/-! ## The time component of the exterior derivative -/

abbrev horiz (v : Fin p → X) : Fin p → X × ℝ := fun i => (v i,0)
abbrev withTime (v : Fin p → X) : Fin (p+1) → X × ℝ :=
  Matrix.vecCons (0,1) (horiz v)

omit [NormedSpace ℝ X] in
theorem skip_space (v : Fin (p+1) → X) (i : Fin (p+1)) :
    i.succ.removeNth (withTime v) = withTime (i.removeNth v) := by
  funext j
  cases j using Fin.cases with
  | zero => rw [Fin.removeNth_apply,Fin.succ_succAbove_zero];rfl
  | succ j => rw [Fin.removeNth_apply,Fin.succ_succAbove_succ];rfl

theorem cylinder (f : Smooth (X × ℝ) (p+1)) (x : X) (t : ℝ) :
    time X (p+1) ((exterior f).val (x,t)) =
      space X (p+1) (fderiv ℝ f.val (x,t) (0,1)) - extDeriv (part f t) x := by
  let R := fderiv ℝ f.val (x,t)
  ext v
  change (alternatizeUncurryFin R) (withTime v) =
    R (0,1) (horiz v) - alternatizeUncurryFin (fderiv ℝ (part f t) x) v
  rw [alternatizeUncurryFin_apply,Fin.sum_univ_succ,alternatizeUncurryFin_apply,
    time_deriv,sub_eq_add_neg,← Finset.sum_neg_distrib]
  simp only [Fin.val_zero,pow_zero,one_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [skip_space,Fin.val_succ,pow_succ,mul_neg_one,neg_smul]
  rfl

theorem cylinder_zero (f : Smooth (X × ℝ) 0) (x : X) (t : ℝ) :
    time X 0 ((exterior f).val (x,t)) = space X 0 (fderiv ℝ f.val (x,t) (0,1)) := by
  ext v
  change alternatizeUncurryFin (fderiv ℝ f.val (x,t)) (withTime v) =
    (fderiv ℝ f.val (x,t) (0,1)) (horiz v)
  rw [alternatizeUncurryFin_apply,Fin.sum_univ_one,Fin.val_zero,pow_zero,one_smul]
  rfl

end DeRham
end Paper
end
