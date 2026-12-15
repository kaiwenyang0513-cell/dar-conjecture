module

public import Paper.DifferentialMinor

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped Pointwise RealInnerProductSpace ContDiff NNReal
noncomputable section
namespace Paper
namespace Minors

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    {n m : ℕ} {f g ψ : X → ℝ} {x v w : X} {C : ℝ≥0}

open Equiv
variable (F : Fin (n+1) → X → ℝ) (V : Fin (n+1) → X)
    (σ : Perm (Fin (n+1)))

/-! ## Antisymmetry cancels the second derivatives in Stokes' formula -/

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

def sign (σ : Perm (Fin (n+1))) : ℝ := ((σ.sign : ℤ) : ℝ)

def factors (i : Fin n) (x : X) := dir (F i.succ) (V (σ i.succ)) x

def tailTerm (x : X) := ∏ i, factors F V σ i x

def crossTerm (i : Fin n) (x : X) :=
  (∏ k ∈ Finset.univ.erase i, factors F V σ k x) *
    dir (factors F V σ i) (V (σ 0)) x

theorem cross_flip (h : ∀ i, ContDiff ℝ ∞ (F i)) (i : Fin n) (x : X) :
    crossTerm F V (σ * swap 0 i.succ) i x = crossTerm F V σ i x := by
  unfold crossTerm
  congr 1
  · refine Finset.prod_congr rfl fun k hk => ?_
    have hn : k.succ ≠ i.succ := fun he => (Finset.mem_erase.mp hk).1 (Fin.succ_injective _ he)
    rw [factors,Perm.mul_apply,swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hn]
    rfl
  unfold factors
  simp only [Perm.mul_apply,swap_apply_right,swap_apply_left]
  exact partial_comm (h i.succ) (V (σ 0)) (V (σ i.succ)) x

theorem cross_cancel (h : ∀ i, ContDiff ℝ ∞ (F i)) (i : Fin n) (x : X) :
    ∑ σ : Perm (Fin (n+1)), sign σ * crossTerm F V σ i x = 0 := by
  let f := fun σ => sign σ * crossTerm F V σ i x
  have he : (∑ σ, f σ) = - ∑ σ, f σ := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.mulRight (swap 0 i.succ)) _ _ fun σ => ?_
    change f σ = - f (σ * swap 0 i.succ)
    simp only [f,cross_flip F V _ h,sign,Perm.sign_mul,Perm.sign_swap (Fin.succ_ne_zero i).symm]
    simp
  change ∑ σ, f σ = 0
  linarith

theorem tail_smooth (h : ∀ i, ContDiff ℝ ∞ (F i)) : ContDiff ℝ ∞ (tailTerm F V σ) :=
  by
    suffices ∀ s : Finset (Fin n), ContDiff ℝ ∞ (fun x => ∏ i ∈ s, factors F V σ i x) from this _
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact contDiff_const
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (smooth_partial (h i.succ) (V (σ i.succ))).mul ih

theorem tail_derivative (h : ∀ i, ContDiff ℝ ∞ (F i)) (x : X) :
    dir (tailTerm F V σ) (V (σ 0)) x = ∑ i, crossTerm F V σ i x := by
  have hf (i) : Differentiable ℝ (factors F V σ i) :=
    (smooth_partial (h _) _).differentiable (by simp)
  unfold dir tailTerm
  rw [fderiv_finsetProd (g:=factors F V σ) (fun i _ => hf i x)]
  simp only [sum_apply,smul_apply,smul_eq_mul,crossTerm,dir]

end Minors
end Paper
end
