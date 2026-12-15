module

public import Paper.FixedEquality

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

open ConvexVol.Radial Metric SupportSets CutFamily

namespace Equality
open Scalar Real
variable {s r t : ℝ} {f g : X → ℝ} {P Q : Set X}

/-! ## First variations at an equality pair, with separate upper
estimates for the sum and the intersection -/

theorem Pair.less (h : Pair s P Q) (b : TheoremB) (hd : d ≠ 0)
    {A B S T : Set X} (ha : Window A) (hb : Window B) (hs : Window S) (ht : Window T)
    (hu : A+B ⊆ S) (hi : A ∩ B ⊆ T) :
    score s (psi volume P) (psi volume Q) (psi volume (P+Q)) (psi volume (P ∩ Q)) ≤
      score s (psi volume A) (psi volume B) (psi volume S) (psi volume T) := by
  have h₁ := coeff_pos h.exponent.1
  have h₂ := pow_pos h₁ d
  have he : coeff s ^ d * psi volume A * psi volume B ≤
      psi volume S ^ s * psi volume T ^ (2-s) := by
    apply (fixed b hd ha hb h.exponent).trans
    exact mul_le_mul (rpow_le_rpow (Tilt.nonneg _ _) (Tilt.mono hs.compact hu)
        (zero_lt_one.trans h.exponent.1).le)
      (rpow_le_rpow (Tilt.nonneg _ _) (Tilt.mono ht.compact hi) (sub_pos.mpr h.exponent.2).le)
      (rpow_nonneg (Tilt.nonneg _ _) _) (rpow_nonneg (Tilt.nonneg _ _) _)
  have hp := psi_pos volume h.left
  have hq := psi_pos volume h.right
  rw [score_eq s hp hq (psi_pos _ h.sum) (psi_pos _ h.inter) h₂,
    score_eq s (psi_pos _ ha) (psi_pos _ hb) (psi_pos _ hs) (psi_pos _ ht) h₂,
    h.exact_value,div_self (by positivity),log_one]
  exact add_le_add_left (log_nonneg ((one_le_div₀
    (mul_pos (mul_pos h₂ (psi_pos volume ha)) (psi_pos volume hb))).mpr he)) _

theorem Pair.variation (h : Pair s P Q) (b : TheoremB) (hd : d ≠ 0)
    {A B S T : ℝ → Set X} {a b' v m : ℝ}
    (hA : A 0 = P) (hB : B 0 = Q) (hS : S 0 = P+Q) (hT : T 0 = P ∩ Q)
    (ha : HasDerivWithinAt (fun t => log (psi volume (A t))) a (Ici 0) 0)
    (hb : HasDerivWithinAt (fun t => log (psi volume (B t))) b' (Ici 0) 0)
    (hv : HasDerivWithinAt (fun t => log (psi volume (S t))) v (Ici 0) 0)
    (hm : HasDerivWithinAt (fun t => log (psi volume (T t))) m (Ici 0) 0)
    (hh : ∀ᶠ t in 𝓝[>] (0:ℝ), Window (A t) ∧ Window (B t) ∧ Window (S t) ∧ Window (T t) ∧
      A t+B t ⊆ S t ∧ A t ∩ B t ⊆ T t) :
    a+b' ≤ s*v+(2-s)*m := by
  have hf := (((hv.const_mul s).add (hm.const_mul (2-s))).sub ha).sub hb
  have h₀ : 0 ≤ s*v+(2-s)*m-a-b' := by
    apply right_min_deriv hf
    filter_upwards [hh] with t ht
    simp only [Pi.sub_apply,Pi.add_apply,hA,hB,hS,hT]
    exact h.less b hd ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2.1 ht.2.2.2.2.2
  linarith only [h₀]

end Equality

end Paper
end
