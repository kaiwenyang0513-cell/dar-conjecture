module

public import Paper.StrictMargin
public import Paper.MatrixLemma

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

namespace Growth
open Scalar Real SectionData
variable {s a b c A B C J δ γ t τ f g h u v w D₀ ε : ℝ} {n k l m p : ℕ}

/-! ## Pointwise cancellation on the transport cells (§6) -/

/-- The logarithm on the left of the strict margin, in additive form. -/
def balance (s : ℝ) (n : ℕ) (A B C J : ℝ) :=
  n*log (coeff s) + log A + log B - s*log C - (2-s)*log J

theorem balance_eq (hs : 1 < s) (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (hj : 0 < J)
    (n : ℕ) :
    balance s n A B C J = log ((coeff s)^n*A*B / (C^s*J^(2-s))) := by
  have hp := pow_pos (coeff_pos hs) n
  have h₁ := rpow_pos_of_pos hc s
  have h₂ := rpow_pos_of_pos hj (2-s)
  rw [log_div (mul_pos (mul_pos hp ha) hb).ne' (mul_pos h₁ h₂).ne',
    log_mul (mul_pos hp ha).ne' hb.ne',log_mul hp.ne' ha.ne',log_pow,
    log_mul h₁.ne' h₂.ne',log_rpow hc,log_rpow hj]
  unfold balance
  ring

theorem negative_log (ha : 0 < a) (hb : 0 < b) : 1-a/b ≤ log b - log a := by
  have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [log_div ha.ne' hb.ne'] at h
  linarith

/-- The two exactly matched masses are A τ and B τ. -/
theorem point_lower (hs : s ∈ Ioo (1:ℝ) 2) (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (hj : 0 < J) (ht : 0 < τ) (hu : 0 < u) (hv : 0 < v)
    (hm : exp ((2-s)*δ) ≤ (coeff s)^n*A*B / (C^s * J^(2-s))) :
    (2-s)*δ + s*(1-u/(C*τ)) + (2-s)*(1-v/(J*τ)) ≤ balance s n (A*τ) (B*τ) u v := by
  have h₁ := log_le_log (exp_pos _) hm
  rw [log_exp,← balance_eq hs.1 ha hb hc hj] at h₁
  have h₂ := negative_log hu (mul_pos hc ht)
  have h₃ := negative_log hv (mul_pos hj ht)
  rw [log_mul hc.ne' ht.ne'] at h₂
  rw [log_mul hj.ne' ht.ne'] at h₃
  unfold balance at h₁ ⊢
  rw [log_mul ha.ne' ht.ne',log_mul hb.ne' ht.ne']
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (zero_lt_one.trans hs.1).le,
    mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hs.2.le)]

/-- Independent factors add their dimensions and their logarithms. -/
theorem split_balance {u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄ : ℝ}
    (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (hu₃ : 0 < u₃) (hu₄ : 0 < u₄)
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hv₃ : 0 < v₃) (hv₄ : 0 < v₄) (m k : ℕ) :
    balance s (m+k) (u₁*v₁) (u₂*v₂) (u₃*v₃) (u₄*v₄) =
      balance s m u₁ u₂ u₃ u₄ + balance s k v₁ v₂ v₃ v₄ := by
  unfold balance
  rw [log_mul hu₁.ne' hv₁.ne',log_mul hu₂.ne' hv₂.ne',log_mul hu₃.ne' hv₃.ne',
    log_mul hu₄.ne' hv₄.ne',Nat.cast_add]
  ring

theorem scalar_jacobian (hs : s ∈ Ioo (1:ℝ) 2) (ha : 0 < a) (hb : 0 < b) :
    log (coeff s) + log a + log b - s*log (a+b) ≤ (2-s)*(b-1) := by
  have hx := logarithmic_first hs.1 hb ha
  rw [add_comm b a] at hx
  linarith only [hx,mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hb)
    (sub_nonneg.mpr hs.2.le)]

theorem jacobian_balance {y z : Fin k → ℝ} (hs : s ∈ Ioo (1:ℝ) 2)
    (hy : ∀ i, 0 < y i) (hz : ∀ i, 0 < z i) :
    balance s k (∏ i, y i) (∏ i, z i) (∏ i, (y i + z i)) 1 ≤
      (2-s) * ((∑ i, z i) - k) := by
  have he := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => scalar_jacobian hs (hy i) (hz i))
  unfold balance
  rw [Real.log_prod (fun i _ => (hy i).ne'),Real.log_prod (fun i _ => (hz i).ne'),
    Real.log_prod (fun i _ => (add_pos (hy i) (hz i)).ne'),log_one,mul_zero,sub_zero]
  simpa only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,← Finset.mul_sum] using he

end Growth

end Paper
end
