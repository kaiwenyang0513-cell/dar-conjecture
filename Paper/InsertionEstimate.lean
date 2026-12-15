module

public import Paper.ContractionBound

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

/-! ## Contraction estimate for the inverse compound cost, including degree zero -/

theorem embed_bound (z : Idx I p → ℝ) : ‖embed p z‖ ≤ ‖z‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro s
  rw [embed_apply]
  split
  · exact norm_le_pi_norm _ _
  rw [norm_zero]
  exact norm_nonneg _

variable [LinearOrder I]

theorem factor_cost (h : A.PosSemidef) (hM : A = Mᵀ*M)
    {z : Idx I p → ℝ} (hz : cost (lift p A) z ≠ ⊤) :
    ∃ u : Idx I p → ℝ, embed p z = rep M (embed p u) ∧
      ‖embed p u‖ ≤ Real.sqrt (cost (lift p A) z).toReal := by
  obtain ⟨w,hw,he⟩ := cost_witness (lift_psd p h) z hz
  refine ⟨lift p M *ᵥ w,?_,?_⟩
  · rw [← hw,hM,rep_embed,Compound.mul,Compound.transpose,mulVec_mulVec]
  rw [he,hM,Compound.mul,Compound.transpose,gram_eval]
  exact (embed_bound _).trans (sup_norm_le _)

theorem insertion_bound (p : ℕ) (C : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ A : Matrix I I ℝ, A.PosSemidef → (∀ i, A i i ≤ C) →
      ∀ (z : Idx I p → ℝ), cost (lift p A) z ≠ ⊤ → ∀ v : I → ℝ,
        ‖insertOp v (embed p z)‖ ≤ B * Real.sqrt (eval A v) *
          Real.sqrt (cost (lift p A) z).toReal := by
  obtain ⟨D,hD,hd⟩ := rep_bound (I:=I) (Real.sqrt C)
  let F : (I → ℝ) →L[ℝ] Op I := insertOp
  refine ⟨D*(‖F‖+1),by positivity,fun A ha hc z hz v => ?_⟩
  obtain ⟨M,hM⟩ := gram ha
  obtain ⟨u,hu,he⟩ := factor_cost ha hM hz
  rw [hu,rep_insert]
  have hv : ‖M *ᵥ v‖ ≤ Real.sqrt (eval A v) := by
    rw [hM,gram_eval]
    exact sup_norm_le _
  have hb : ‖F (M *ᵥ v)‖ ≤ (‖F‖+1)*Real.sqrt (eval A v) :=
    (F.le_opNorm _).trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) hv
      (norm_nonneg _) (by positivity))
  apply (hd M (gram_bound (by rwa [← hM])) _).trans
  rw [mul_assoc D,mul_assoc D]
  exact mul_le_mul_of_nonneg_left
    (((F _).le_opNorm _).trans (mul_le_mul hb he (norm_nonneg _) (by positivity))) hD.le

end Compound
end Paper
end
