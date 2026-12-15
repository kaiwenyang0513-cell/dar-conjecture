module

public import Paper.Commutator
public import Paper.KernelControl

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Blur
open Quadratic Bochner Metric ContinuousLinearMap
open scoped Convolution ContDiff
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {f g : X → Y} {x v : X} {r : ℝ} {n : ℕ} {K U : Set X}

variable [HasContDiffBump X] {L : X → Y →L[ℝ] Z}

/-! ## Uniform boundedness of the derivative of the commutator -/

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [CompleteSpace Y] [CompleteSpace Z] [HasContDiffBump X] in
theorem control (h : ContDiff ℝ ∞ L) (hc : HasCompactSupport L) (v : X) :
    ∃ M : ℝ, 0 < M ∧ (∀ x, ‖part v L x‖ ≤ M) ∧ ∀ x z, ‖L x-L (x-z)‖ ≤ M*‖z‖ := by
  obtain ⟨R,hr⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc h (by simp)
  obtain ⟨A,hA⟩ := (hc.fderiv_apply ℝ v).exists_bound_of_continuous
    ((h.continuous_fderiv (by simp)).clm_apply continuous_const)
  refine ⟨|A|+R+1,by positivity,fun x => (hA x).trans (by linarith [le_abs_self A,R.coe_nonneg]),?_⟩
  intro x z
  have ht := hr.dist_le_mul x (x-z)
  rw [dist_eq_norm,dist_eq_norm,sub_sub_cancel] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg A]) (norm_nonneg _))

theorem comm_control (h : ContDiff ℝ ∞ L) (hc : HasCompactSupport L)
    (hf : MemLp f 2 μ) {M : ℝ} (hv : ∀ x, ‖part v L x‖ ≤ M)
    (hl : ∀ x z, ‖L x-L (x-z)‖ ≤ M*‖z‖) (n : ℕ) (x : X) :
    ‖comm μ L v n f x‖ ≤ ∫ z, M * major μ v n z * ‖f (x-z)‖ ∂μ := by
  rw [comm_formula h hc hf]
  have hg := (major_cont μ v n).const_mul M
  have hg' : HasCompactSupport (fun z => M * major μ v n z) := (major_compact μ v n).mul_left
  have hi := hg'.convolutionExists_left (lsmul ℝ ℝ) hg
    (hf.norm.locallyIntegrable (by norm_num)) x
  refine norm_integral_le_of_norm_le hi ?_
  filter_upwards with z
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (nonneg μ n z)]
  have h₁ := mul_le_mul_of_nonneg_left ((part v L x).le_of_opNorm_le (hv x) (f (x-z)))
    (nonneg μ n z)
  have h₂ := mul_le_mul_of_nonneg_left ((L x-L (x-z)).le_of_opNorm_le (hl x z) (f (x-z)))
    (norm_nonneg (part v (mollifier μ n) z))
  exact (add_le_add h₁ h₂).trans_eq (by rw [major]; ring)

theorem comm_bound (h : ContDiff ℝ ∞ L) (hc : HasCompactSupport L)
    (μ : Measure X) [μ.IsAddHaarMeasure] (v : X) :
    ∃ C : ℝ, 0 < C ∧ ∀ n f, MemLp f 2 μ →
      MemLp (comm μ L v n f) 2 μ ∧ size μ (comm μ L v n f) ≤ C * size μ f := by
  obtain ⟨M,hm,hv,hl⟩ := control h hc v
  refine ⟨(M*(∫ z, major μ v 0 z ∂μ))^2,sq_pos_of_pos (mul_pos hm (major_lower _ _ _)),?_⟩
  intro n f hf
  have hh := young ((major_cont μ v n).const_mul M)
    (show HasCompactSupport (fun z => M * major μ v n z) from (major_compact μ v n).mul_left)
    (fun z => mul_nonneg hm.le (major_pos _ _ _ _))
    (by rw [integral_const_mul]; exact mul_pos hm (major_lower _ _ _))
    hf (comm_smooth h hc hf v n).continuous.aestronglyMeasurable
    (comm_control h hc hf hv hl n)
  rwa [integral_const_mul,major_mass] at hh

end Blur
end Paper
end
