module

public import Paper.LabelMass

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Cells
open Real Scalar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} {L : ι → E →L[ℝ] ℝ} {a b : ι → ℝ} {i j : ι} {x y : E}
    {r s : ℝ} {S : Set E}

/-! ## Local Lipschitz control for differentiation under the integral -/

variable [Fintype ι] [Nonempty ι]

theorem exp_difference {u v : ℝ} : exp u - exp v ≤ (u-v)*exp u := by
  have h := add_one_le_exp (v-u)
  rw [exp_sub,le_div_iff₀ (exp_pos _)] at h
  linarith

theorem peak_lipschitz_aux (hr : 0 < r) (L : ι → E →L[ℝ] ℝ) (a b : ι → ℝ) (x : E) :
    peak r L b x - peak r L a x ≤ r*‖b-a‖ * peak r L b x := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i => exp (r*(L i x+b i)))
  change peak r L b x = _ at hi
  have hn : b i-a i ≤ ‖b-a‖ := (le_abs_self _).trans (norm_le_pi_norm (b-a) i)
  rw [hi]
  refine ((sub_le_sub_left (peak_ge r L a x i) _).trans exp_difference).trans ?_
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  rw [← mul_sub,add_sub_add_left_eq_sub]
  exact mul_le_mul_of_nonneg_left hn hr.le

theorem peak_line (hr : 0 < r) (L : ι → E →L[ℝ] ℝ) (a b : ι → ℝ) (x : E) :
    LipschitzOnWith (Real.nnabs (r*‖b‖*exp (r*‖b‖)*peak r L a x))
      (fun t : ℝ => peak r L (a+t • b) x) (Ioo (-1) 1) := by
  have h (u v : ℝ) (hu : u ∈ Ioo (-1:ℝ) 1) :
      peak r L (a+u • b) x - peak r L (a+v • b) x ≤
        r*‖b‖*exp (r*‖b‖)*peak r L a x*|u-v| := by
    have he := peak_lipschitz_aux hr L (a+v • b) (a+u • b) x
    rw [add_sub_add_left_eq_sub,← sub_smul,norm_smul,Real.norm_eq_abs] at he
    have hp := peak_comparison hr L a (a+u • b) x
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs] at hp
    have hu' : |u| * ‖b‖ ≤ ‖b‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (abs_lt.mpr hu).le
    have ht := hp.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hu' hr.le)) (peak_pos _ _ _ _).le)
    exact (he.trans (mul_le_mul_of_nonneg_left ht (by positivity))).trans_eq (by ring)
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  rw [Real.dist_eq,Real.dist_eq,Real.coe_nnabs,abs_of_nonneg
    (show 0 ≤ r*‖b‖*exp (r*‖b‖)*peak r L a x from mul_nonneg (by positivity) (peak_pos _ _ _ _).le)]
  apply abs_sub_le_iff.mpr
  exact ⟨h u v hu,by simpa only [abs_sub_comm v u] using h v u hv⟩

end Cells
end Paper
end
