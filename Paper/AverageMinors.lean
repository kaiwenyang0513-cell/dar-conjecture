module

public import Paper.MatrixDeriv
public import Paper.Decomposable

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Compound

variable {I J K : Type*} [LinearOrder I] [LinearOrder J] [LinearOrder K]
    [Fintype I] [Fintype J] [Fintype K] {p : ℕ}

open scoped MatrixOrder

/-! ## Reduction of the logarithmic derivative to simple forms (§6) -/

def diagSum (v : I → ℝ) (s : Idx I p) := ∑ i, v (pick s i)

omit [Fintype I] in
theorem product_deriv (v : I → ℝ) (s : Idx I p) :
    HasDerivAt (fun t => weights p (fun i => 1+t*v i) s) (diagSum v s) 0 := by
  have h (i : Fin p) : HasDerivAt (fun t => 1+t*v (pick s i)) (v (pick s i)) 0 := by
    simpa only [one_mul] using
      (((hasDerivAt_id' (0:ℝ)).mul_const (v (pick s i))).const_add 1)
  simpa only [weights,diagSum,zero_mul,add_zero,Finset.prod_const_one,one_smul] using
    HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ => h i)

theorem diagonal_deriv (v : I → ℝ) (ω : Idx I p → ℝ) :
    HasDerivAt (fun t => energy (diagonal (fun i => 1+t*v i)) ω)
      (∑ s, (ω s)^2 * diagSum v s) 0 := by
  simp_rw [energy,on_diagonal,eval_diag]
  exact HasDerivAt.fun_sum (fun s _ => (product_deriv v s).const_mul _)

variable {F : ℝ → Matrix I I ℝ} {v : I → ℝ}

theorem minor_deriv (hf : F 0 = 1) (h : DMat F (diagonal v)) (ω : Idx I p → ℝ) :
    HasDerivAt (fun t => energy (F t) ω) (∑ s, (ω s)^2 * diagSum v s) 0 := by
  have he : F 0 = diagonal (fun i => 1+(0:ℝ)*v i) := by
    simp only [hf,zero_mul,add_zero,diagonal_one]
  exact (h.lift_eval ω (DMat.tangent v) he).left (diagonal_deriv v ω)

theorem log_minor_deriv (hf : F 0 = 1) (h : DMat F (diagonal v)) {ω : Idx I p → ℝ}
    (hw : ω ≠ 0) :
    HasDerivAt (fun t => Real.log (energy (F t) ω))
      ((∑ s, (ω s)^2 * diagSum v s) / ∑ s, (ω s)^2) 0 := by
  have he : energy (F 0) ω = ∑ s, (ω s)^2 := by
    rw [energy,hf,one,eval,one_mulVec]
    simp only [dotProduct,pow_two]
  have hp : (F 0).PosDef := by rw [hf]; exact PosDef.one
  have hd := (minor_deriv hf h ω).log (energy_pos hp hw).ne'
  rwa [he] at hd

theorem axis_deriv (hf : F 0 = 1) (h : DMat F (diagonal v)) (s : Idx I p) :
    HasDerivAt (fun t => Real.log (energy (F t) (Pi.single s 1))) (diagSum v s) 0 := by
  have hw : (Pi.single s 1 : Idx I p → ℝ) ≠ 0 := by
    intro he
    simpa using congrFun he s
  have ht := log_minor_deriv hf h hw
  simpa [Pi.single_apply,ite_pow,ite_mul] using ht

theorem average_lower (hf : F 0 = 1) (h : DMat F (diagonal v))
    {c : ℝ} (hc : ∀ s : Idx I p, c ≤ deriv (fun t => Real.log (energy (F t) (Pi.single s 1))) 0)
    {ω : Idx I p → ℝ} (hw : ω ≠ 0) :
    c ≤ deriv (fun t => Real.log (energy (F t) ω)) 0 := by
  have hp : 0 < ∑ s, (ω s)^2 := by
    have hn := energy_pos (A := (1 : Matrix I I ℝ)) PosDef.one hw
    rw [energy,one,eval,one_mulVec] at hn
    simpa only [dotProduct,pow_two] using hn
  rw [(log_minor_deriv hf h hw).deriv,le_div_iff₀' hp,Finset.sum_mul]
  exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
    ((hc s).trans_eq (axis_deriv hf h s).deriv) (sq_nonneg _)

end Compound
end Paper
end
