module

public import Paper.InsertionEstimate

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

/-! ## Bounded inverse on the image of a fixed semidefinite matrix -/

theorem pairing_bound (v w : I → ℝ) : v ⬝ᵥ w ≤ (Fintype.card I:ℝ) * ‖v‖ * ‖w‖ := by
  rw [mul_assoc,dotProduct]
  have hu (i : I) : v i*w i ≤ ‖v‖*‖w‖ := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_mul (norm_le_pi_norm v i) (norm_le_pi_norm w i)
      (abs_nonneg _) (norm_nonneg _)
  exact (Finset.sum_le_sum (s:=Finset.univ) fun i _ => hu i).trans_eq (by simp)

theorem on_image (h : A.PosSemidef) :
    ∃ C : ℝ, 0 < C ∧ ∀ v, cost A v ≠ ⊤ → (cost A v).toReal ≤ C*‖v‖^2 := by
  let F := A.mulVecLin
  obtain ⟨G,hG⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  let D := G.toContinuousLinearMap
  let b := (Fintype.card I:ℝ) * ‖D‖
  refine ⟨b+1,by unfold b; positivity,fun v hv => ?_⟩
  let z : LinearMap.range F := ⟨v,(cost_range h).mp hv⟩
  have he : A *ᵥ D z = v :=
    congrArg (fun x : LinearMap.range F => x.val) (DFunLike.congr_fun hG z)
  have hc := cost_image h (D z)
  rw [he] at hc
  rw [hc,ENNReal.toReal_ofReal (eval_nonneg h _),eval,he]
  refine (pairing_bound _ _).trans ?_
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (D.le_opNorm z) (Nat.cast_nonneg (α:=ℝ) (Fintype.card I))) (norm_nonneg v)
  refine hh.trans ?_
  change _ * (_ * ‖v‖) * ‖v‖ ≤ _
  unfold b
  nlinarith [sq_nonneg ‖v‖]

theorem relative_cost (h : A.PosSemidef) (hc : 0 < c) :
    ∃ D : ℝ, 0 < D ∧ ∀ B : Matrix I I ℝ, A ≤ c • B → B ≤ c • A →
      ∀ v, cost B v ≠ ⊤ → (cost B v).toReal ≤ D*‖v‖^2 := by
  obtain ⟨C,hC,hu⟩ := on_image h
  refine ⟨c*C,by positivity,fun B h₁ h₂ v hv => ?_⟩
  have hi : c⁻¹ • A ≤ B := by
    have hh := smul_le_smul_of_nonneg_left h₁ (inv_nonneg.mpr hc.le)
    rwa [inv_smul_smul₀ hc.ne'] at hh
  have he := cost_enlarge hi v
  have hf := cost_enlarge h₂ v
  rw [cost_scale hc] at he
  have ha : cost A v ≠ ⊤ := by
    have hh := ne_top_of_le_ne_top hv hf
    rw [← inv_inv c,cost_scale (inv_pos.mpr hc)] at hh
    intro ht
    rw [ht,ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr hc))] at hh
    exact hh rfl
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha) he
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc.le] at hh
  rw [mul_assoc]
  exact hh.trans (mul_le_mul_of_nonneg_left (hu v ha) hc.le)

end Compound
end Paper
end
