module

public import Paper.ComplexMoments

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {K L D : Set X} {μ : Measure X} [μ.IsAddHaarMeasure]

local notation "d" => Module.finrank ℝ X

namespace Moments
open ConvexVol.Volumes

/-! ## Interpolating the integrals and bounding their multilinear coefficients -/

open Metric
variable {A B : Set X} {t R : ℝ}

def block (μ : Measure X) (A B : Set X) (j : ℕ) : Argument X [×(d+j+j)]→L[ℂ] ℂ :=
  ∑ i, ((↑(denom (node (d+j)) i) : ℂ)⁻¹) •
    ∫ x in mix (1-node (d+j) i) (node (d+j) i) A B, kernel i j x ∂μ

theorem block_apply (μ : Measure X) [μ.IsAddHaarMeasure] (ha : Shape A) (hb : Shape B)
    (u : Direction X) (j : ℕ) (hn : 0 < d+j) (ht : t ∈ Icc (0:ℝ) 1) :
    block μ A B j (fun _ => (1,(t:ℂ),u)) =
      ∫ x in mix (1-t) t A B, (u x)^j ∂μ := by
  rw [complex_moment μ ha hb u j hn ht,block,sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := ContinuousOn.integrableOn_compact (μ:=μ) (f:=kernel (X:=X) i j)
    (compact_mix (1-node (d+j) i) (node (d+j) i) ha.compact hb.compact)
    (kernel_cont i j).continuousOn
  rw [smul_apply,smul_eq_mul,ContinuousMultilinearMap.integral_apply (φ:=kernel i j) (μ:=μ.restrict _) hi]
  simp only [kernel_apply,integral_const_mul,lagrange,Complex.ofReal_mul,Complex.ofReal_inv,mul_assoc]

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem inside (h : A ∪ B ⊆ closedBall 0 R) (ht : t ∈ Icc (0:ℝ) 1) :
    mix (1-t) t A B ⊆ closedBall 0 R := by
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact convex_closedBall (0:X) R (h (.inl hx)) (h (.inr hy))
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)

theorem norm_scalar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (a : ℂ) (x : E) :
    ‖a • x‖ = ‖a‖ * ‖x‖ := norm_smul _ _

omit [BorelSpace X] in
theorem block_norm (μ : Measure X) [μ.IsAddHaarMeasure] (ha : Shape A) (hb : Shape B)
    (hr : 0 ≤ R) (h : A ∪ B ⊆ closedBall 0 R) (j : ℕ) (hn : 0 < d+j) :
    ‖block μ A B j‖ ≤ (4 * Real.exp 1)^(d+j) * R^j * μ.real (closedBall 0 R) := by
  let n := d+j
  let C := 2^n * R^j * μ.real (closedBall 0 R)
  have hc : 0 ≤ C := by unfold C; positivity
  have bound (i : Fin (n+1)) :
      ‖∫ x in mix (1-node n i) (node n i) A B, kernel i j x ∂μ‖ ≤ C := by
    have hs := inside h (node_mem hn i)
    refine (norm_setIntegral_le_of_norm_le_const (C:=2^n*R^j)
      (compact_mix _ _ ha.compact hb.compact).measure_lt_top ?_).trans
      (mul_le_mul_of_nonneg_left (measureReal_mono hs (isCompact_closedBall _ _).measure_lt_top.ne)
        (by positivity))
    intro x hx
    have hx' : ‖x‖ ≤ R := by simpa only [mem_closedBall,dist_zero_right] using hs hx
    exact (norm_kernel i j hn x).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx' j) (by positivity))
  unfold block
  refine (norm_sum_le (E:=Argument X [×(d+j+j)]→L[ℂ] ℂ) _ _).trans (le_trans (b:=∑ i, |denom (node n) i|⁻¹*C) ?_ ?_)
  · refine Finset.sum_le_sum (fun i _ => ?_)
    rw [norm_scalar (E:=Argument X [×(d+j+j)]→L[ℂ] ℂ),norm_inv,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (bound i) (by positivity)
  rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (denom_sum n) hc).trans_eq ?_
  unfold C n
  rw [show (4:ℝ) * Real.exp 1 = 2 * Real.exp 1 * 2 by ring,mul_pow (2 * Real.exp 1)]
  ring

end Moments

end Paper
end
