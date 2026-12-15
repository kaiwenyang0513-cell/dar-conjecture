module

public import Paper.Parameters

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

/-! ## Differentiating the fixed-exponent quotient at a right minimum -/

open Scalar

def score (s A B V M : ℝ) :=
  s*Real.log V + (2-s)*Real.log M - Real.log A - Real.log B

variable {s : ℝ}

theorem score_eq {A B V M C : ℝ} (s : ℝ) (ha : 0 < A) (hb : 0 < B) (hv : 0 < V)
    (hm : 0 < M) (hc : 0 < C) :
    score s A B V M = Real.log (V^s * M^(2-s) / (C*A*B)) + Real.log C := by
  rw [score,Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity)
    (by positivity),Real.log_rpow hv,Real.log_rpow hm,Real.log_mul (by positivity) hb.ne',
    Real.log_mul hc.ne' ha.ne']
  ring

theorem right_min_deriv {f : ℝ → ℝ} {a : ℝ} (hf : HasDerivWithinAt f a (Ici 0) 0)
    (hm : ∀ᶠ t in 𝓝[>] (0:ℝ), f 0 ≤ f t) : 0 ≤ a := by
  rw [hasDerivWithinAt_iff_tendsto_slope,Ici_sdiff_left] at hf
  apply ge_of_tendsto hf
  filter_upwards [hm,self_mem_nhdsWithin] with t ht hh
  rw [slope_def_field,sub_zero]
  exact div_nonneg (sub_nonneg.mpr ht) (le_of_lt hh)

theorem score_deriv (s : ℝ) {A B V M : ℝ → ℝ} {a b v m : ℝ}
    (ha : 0 < A 0) (hb : 0 < B 0) (hv : 0 < V 0) (hm : 0 < M 0)
    (hA : HasDerivWithinAt A a (Ici 0) 0) (hB : HasDerivWithinAt B b (Ici 0) 0)
    (hV : HasDerivWithinAt V v (Ici 0) 0) (hM : HasDerivWithinAt M m (Ici 0) 0)
    (hl : ∀ᶠ t in 𝓝[>] (0:ℝ), score s (A 0) (B 0) (V 0) (M 0) ≤
      score s (A t) (B t) (V t) (M t)) :
    0 ≤ s*(v/V 0) + (2-s)*(m/M 0) - a/A 0 - b/B 0 :=
  right_min_deriv (f:=fun t => score s (A t) (B t) (V t) (M t))
    (((((hV.log hv.ne').const_mul s).add ((hM.log hm.ne').const_mul (2-s))).sub
      (hA.log ha.ne')).sub (hB.log hb.ne')) hl

theorem scale_deriv {A B V M F G H I : ℝ} (hs : 0 < s) (ha : 0 < A) (hb : 0 < B)
    (hv : 0 < V) (hm : 0 < M)
    (h : 0 ≤ s*(-H/V)+(2-s)*(-I/M)-(-F/A)-(-G/B)) :
    H + (2-s)*V/(s*M)*I ≤ 1/(s*A/V)*F + 1/(s*B/V)*G := by
  have he : V/s * (s*(-H/V)+(2-s)*(-I/M)-(-F/A)-(-G/B)) =
      1/(s*A/V)*F + 1/(s*B/V)*G - (H + (2-s)*V/(s*M)*I) := by
    field_simp
    ring
  exact sub_nonneg.mp (he ▸ mul_nonneg (div_pos hv hs).le h)

variable {N : ℕ} [NeZero N] {U : Rotation X N}

theorem Extremal.score_le (h : Extremal U s K L) {P Q S : Set X}
    (hc : Candidate U P Q) (hS : Window S) (hsum : P+Q ⊆ S) :
    score s (volume.real K) (volume.real L) (volume.real (K+L)) (volume.real (K ∩ L)) ≤
    score s (volume.real P) (volume.real Q) (volume.real S) (volume.real (P ∩ Q)) := by
  have hc₀ := pow_pos (coeff_pos h.exponent.1) d
  have hk := h.windows.1
  have hl := h.windows.2
  have hp := hc.windows.1
  have hq := hc.windows.2
  rw [score_eq _ (hk.pos volume) (hl.pos volume) ((hk.add hl).pos volume)
    ((hk.inter hl).pos volume) hc₀,score_eq _ (hp.pos volume) (hq.pos volume)
    (hS.pos volume) ((hp.inter hq).pos volume) hc₀]
  refine add_le_add_left (Real.log_le_log (ratio_pos volume h.exponent.1 hk hl)
    ((h.least P Q hc).trans ?_)) _
  have ha := hp.pos volume
  have hb := hq.pos volume
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow measureReal_nonneg
        (measureReal_mono hsum hS.compact.measure_lt_top.ne)
        (zero_lt_one.trans h.exponent.1).le) (Real.rpow_nonneg measureReal_nonneg _))
    (by positivity)

end Paper
end
