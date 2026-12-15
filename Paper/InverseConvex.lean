module

public import Paper.Simultaneous
public import Paper.PositiveSum
public import Paper.Compression

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Compound

variable {I J K : Type*} [LinearOrder I] [LinearOrder J] [LinearOrder K]
    [Fintype I] [Fintype J] [Fintype K] {p : ℕ}

open scoped MatrixOrder

/-! ## Decreasing, logarithmically convex exterior energies (§6) -/

variable {A B C : Matrix I I ℝ} {a b : ℝ}

def energy (A : Matrix I I ℝ) (ω : Idx I p → ℝ) : ℝ := eval (lift p A) ω

theorem energy_congruence (A : Matrix I I ℝ) (T : Matrix I J ℝ) (ω : Idx J p → ℝ) :
    energy (Tᵀ*A*T) ω = energy A (lift p T *ᵥ ω) := by
  rw [energy,energy,mul,mul,transpose,eval_congr]

theorem energy_pos (ha : A.PosDef) {ω : Idx I p → ℝ} (hw : ω ≠ 0) :
    0 < energy A ω := eval_pos (lift_pd p ha) hw

theorem energy_antitone (ha : A.PosDef) (hb : B.PosDef) (h : A ≤ B)
    (ω : Idx I p → ℝ) : energy B⁻¹ ω ≤ energy A⁻¹ ω :=
  eval_mono (lift_mono p hb.inv.posSemidef (inv_antitone ha hb h)) ω

theorem segment_formula {T : Matrix I I ℝ} {v : I → ℝ}
    (ht : IsUnit T) (ha : Tᵀ*A*T = 1) (hb : Tᵀ*B*T = diagonal v)
    (hv : ∀ i, 0 < a + b * v i) (ω : Idx I p → ℝ) :
    energy (a • A + b • B)⁻¹ ω =
      ∑ s, ((lift p Tᵀ *ᵥ ω) s)^2 * ∏ i, (a+b*v (pick s i))⁻¹ := by
  rw [diag_segment_inv ht ha hb hv,← transpose_transpose T,transpose_transpose Tᵀ,
    energy_congruence,energy,on_diagonal,eval_diag]
  rfl

/-- Simultaneous diagonalization turns the segment into a sum
of products of reciprocals of positive affine functions. -/
theorem inv_log_convex (hA : A.PosDef) (hB : B.PosDef) (ω : Idx I p → ℝ)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    energy (a • A + b • B)⁻¹ ω ≤ (energy A⁻¹ ω)^a * (energy B⁻¹ ω)^b := by
  obtain ⟨T,v,ht,h₁,h₂⟩ := simultaneous hA hB.isHermitian
  have hv := congr_pd hB ht
  rw [h₂,posDef_diagonal_iff] at hv
  have x := segment_formula ht h₁ h₂ (a:=1) (b:=0) (fun i => by simp) ω
  have y := segment_formula ht h₁ h₂ (a:=0) (b:=1) (fun i => by simpa using hv i) ω
  simp only [one_smul,zero_smul,add_zero,zero_add,zero_mul,one_mul,inv_one,
    Finset.prod_const_one,mul_one] at x y
  rw [segment_formula ht h₁ h₂ (fun i => add_pos ha (mul_pos hb (hv i))),x,y]
  exact log_convex_sum (v := fun s i => v (pick s i)) (fun _ _ => hv _)
    (fun _ => sq_nonneg _) ha hb hab

theorem Mix.energy_log (h : Mix A B C a b) (hA : A.PosDef) (hB : B.PosDef) (hC : C.PosDef)
    {ω : Idx I p → ℝ} (hw : ω ≠ 0) (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    Real.log (energy C ω) ≤ a * Real.log (energy A ω) + b * Real.log (energy B ω) := by
  have h₁ := energy_antitone ((hA.inv.smul ha).add (hB.inv.smul hb)) hC.inv
    (h.inv_concave hA hB hC) ω
  have h₂ := h₁.trans (inv_log_convex hA.inv hB.inv ω ha hb hab)
  rw [unit_inv hA.isUnit,unit_inv hB.isUnit,unit_inv hC.isUnit] at h₂
  have h₃ := Real.log_le_log (energy_pos hC hw) h₂
  rw [Real.log_mul (Real.rpow_pos_of_pos (energy_pos hA hw) a).ne'
    (Real.rpow_pos_of_pos (energy_pos hB hw) b).ne',
    Real.log_rpow (energy_pos hA hw),Real.log_rpow (energy_pos hB hw)] at h₃
  exact h₃

end Compound
end Paper
end
