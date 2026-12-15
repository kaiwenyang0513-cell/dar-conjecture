module

public import Paper.CellCover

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

/-! ## The four pulled-back densities -/

variable {u₁ u₂ u₃ u₄ f₁ f₂ f₃ f₄ d₁ d₂ : ℝ} {y z : Fin k → ℝ}

/-- Add the density, label and Jacobian inequalities before integration. -/
theorem point_upper (hs : s ∈ Ioo (1:ℝ) 2)
    (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (hu₃ : 0 < u₃) (hu₄ : 0 < u₄)
    (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) (hf₃ : 0 < f₃) (hf₄ : 0 < f₄)
    (hy : ∀ i, 0 < y i) (hz : ∀ i, 0 < z i)
    (hu : balance s m u₁ u₂ u₃ u₄ ≤ (2-s)*(D₀-m+p-d₁))
    (hf : balance s 0 f₁ f₂ f₃ f₄ ≤ (2-s)*d₂)
    (hd : d₂-d₁ ≤ ε) (hl : (l:ℝ) = m+(k:ℝ)-p) :
    balance s (m+k) (u₁*f₁*∏ i, y i) (u₂*f₂*∏ i, z i)
      (u₃*f₃*∏ i, (y i+z i)) (u₄*f₄) ≤ (2-s)*((∑ i, z i)+D₀-l+ε) := by
  have hj := jacobian_balance hs hy hz
  have h₁ := split_balance (s:=s) hu₁ hu₂ hu₃ hu₄ hf₁ hf₂ hf₃ hf₄ m 0
  have h₂ := split_balance (s:=s) (mul_pos hu₁ hf₁) (mul_pos hu₂ hf₂) (mul_pos hu₃ hf₃)
    (mul_pos hu₄ hf₄) (Finset.prod_pos (s:=Finset.univ) fun i _ => hy i) (Finset.prod_pos (s:=Finset.univ) fun i _ => hz i)
    (Finset.prod_pos (s:=Finset.univ) fun i _ => add_pos (hy i) (hz i)) zero_lt_one m k
  rw [Nat.add_zero] at h₁
  rw [mul_one] at h₂
  rw [h₂,h₁,hl]
  linarith only [hu,hf,hj,mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hs.2.le)]

/-- Multiply through by the source probability density. This formulation
does not require integrating logarithms that may be unbounded. -/
theorem cancel_logs (hs : s ∈ Ioo (1:ℝ) 2) (ht : 0 < τ)
    (h : (2-s)*δ + s*(1-u/(C*τ)) + (2-s)*(1-v/(J*τ)) ≤ (2-s)*(w-l+ε)) :
    ((l:ℝ)+δ-ε)*τ ≤ w*τ + s/(2-s)*(u/C-τ) + (v/J-τ) := by
  have hs' := sub_pos.mpr hs.2
  have h₁ := mul_le_mul_of_nonneg_right h ht.le
  apply le_of_mul_le_mul_left _ hs'
  have h₂ (x y : ℝ) : (1-x/(y*τ))*τ = τ-x/y := by
    rw [sub_mul,one_mul,div_mul_eq_div_div,div_mul_cancel₀ _ ht.ne']
  rw [add_mul,add_mul,mul_assoc s,h₂,mul_assoc (2-s) (1-v/(J*τ)),h₂] at h₁
  rw [mul_add,mul_add,← mul_assoc (2-s) (s/(2-s)),mul_div_cancel₀ _ hs'.ne']
  linarith only [h₁]

theorem point_balance (hs : s ∈ Ioo (1:ℝ) 2)
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (hj : 0 < J) (ht : 0 < τ)
    (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (hu₃ : 0 < u₃) (hu₄ : 0 < u₄)
    (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) (hf₃ : 0 < f₃) (hf₄ : 0 < f₄)
    (hy : ∀ i, 0 < y i) (hz : ∀ i, 0 < z i)
    (hu : balance s m u₁ u₂ u₃ u₄ ≤ (2-s)*(D₀-m+p-d₁))
    (hf : balance s 0 f₁ f₂ f₃ f₄ ≤ (2-s)*d₂)
    (hd : d₂-d₁ ≤ ε) (hl : (l:ℝ) = m+(k:ℝ)-p)
    (hm : exp ((2-s)*δ) ≤ (coeff s)^(m+k)*A*B / (C^s * J^(2-s)))
    (h₁ : u₁*f₁*(∏ i, y i) = A*τ) (h₂ : u₂*f₂*(∏ i, z i) = B*τ) :
    ((l:ℝ)+δ-ε)*τ ≤ ((∑ i, z i)+D₀)*τ +
      s/(2-s)*(u₃*f₃*(∏ i, (y i+z i))/C-τ) + (u₄*f₄/J-τ) := by
  have he := point_upper hs hu₁ hu₂ hu₃ hu₄ hf₁ hf₂ hf₃ hf₄ hy hz hu hf hd hl
  rw [h₁,h₂] at he
  apply cancel_logs hs ht
  exact (point_lower hs ha hb hc hj ht
    (mul_pos (mul_pos hu₃ hf₃) (Finset.prod_pos (s:=Finset.univ) fun i _ => add_pos (hy i) (hz i)))
    (mul_pos hu₄ hf₄) hm).trans he

end Growth

end Paper
end
