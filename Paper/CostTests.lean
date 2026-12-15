module

public import Paper.ExtendedCost

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Compound

variable {I J K : Type*}
    [Fintype I] [Fintype J] [Fintype K] {p : ℕ}

open scoped MatrixOrder

open MeasureTheory TopologicalSpace
open scoped ENNReal
variable {A B : Matrix I I ℝ} {H : Matrix I J ℝ} {R : Matrix J I ℝ} {v w : I → ℝ}
    {c : ℝ} {C : ℝ≥0∞}

/-! ## Measurability and countable testing for the inverse quadratic form -/

theorem payoff_continuous (A : Matrix I I ℝ) (v : I → ℝ) : Continuous (payoff A v) := by
  unfold payoff eval Matrix.mulVec dotProduct
  fun_prop

theorem cost_countable (A : Matrix I I ℝ) (v : I → ℝ) :
    cost A v = ⨆ n : ℕ, ENNReal.ofReal (payoff A v (denseSeq (I → ℝ) n)) := by
  apply le_antisymm _ (iSup_le fun n => payoff_le _ _ _)
  refine iSup_le fun w => (denseRange_denseSeq (I → ℝ)).induction_on
    (p:=fun w => ENNReal.ofReal (payoff A v w) ≤
      ⨆ n : ℕ, ENNReal.ofReal (payoff A v (denseSeq (I → ℝ) n))) w ?_ ?_
  · exact isClosed_le (ENNReal.continuous_ofReal.comp (payoff_continuous A v)) continuous_const
  exact fun n => le_iSup (fun k => ENNReal.ofReal (payoff A v (denseSeq (I → ℝ) k))) n

variable {Z : Type*} [MeasurableSpace Z]

theorem measurable_payoff {M : Z → Matrix I I ℝ} {f g : Z → I → ℝ}
    (hm : ∀ i j, Measurable (fun x => M x i j)) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => payoff (M x) (f x) (g x)) := by
  simp only [payoff,eval,Matrix.mulVec,dotProduct]
  have h₁ (i : I) : Measurable (fun x => f x i) := (measurable_pi_apply _).comp hf
  have h₂ (i : I) : Measurable (fun x => g x i) := (measurable_pi_apply _).comp hg
  exact (measurable_const.mul (Finset.measurable_fun_sum _ fun i _ => (h₁ i).mul (h₂ i))).sub
    (Finset.measurable_fun_sum _ fun i _ => (h₂ i).mul
      (Finset.measurable_fun_sum _ fun j _ => (hm i j).mul (h₂ j)))

theorem measurable_cost {M : Z → Matrix I I ℝ} {f : Z → I → ℝ}
    (hm : ∀ i j, Measurable (fun x => M x i j)) (hf : Measurable f) :
    Measurable (fun x => cost (M x) (f x)) := by
  simp_rw [cost_countable]
  exact Measurable.iSup fun _ => (measurable_payoff hm hf measurable_const).ennreal_ofReal

omit [Fintype I] [Fintype J] in
theorem measurable_lift [LinearOrder I] [LinearOrder J] {M : Z → Matrix I J ℝ}
    (hm : ∀ i j, Measurable (fun x => M x i j)) (p : ℕ) (i : Idx I p) (j : Idx J p) :
    Measurable (fun x => lift p (M x) i j) := by
  have hc : Continuous fun A : Fin p → Fin p → ℝ => (Matrix.of A).det :=
    (continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)).matrix_det
  exact hc.measurable.comp (Measurable.of_eval fun k => Measurable.of_eval fun l =>
    hm (pick i k) (pick j l))

end Compound
end Paper
end
