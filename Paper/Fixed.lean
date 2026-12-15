module

public import Paper.Implication
public import Paper.Exponent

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

/-! ## Section 2. Failure at a single fixed exponent -/

open Scalar

def Fixed (μ : Measure X) (s : ℝ) (P Q : Set X) : Prop :=
  coeff s^d * psi μ P * psi μ Q ≤ psi μ (P+Q)^s * psi μ (P ∩ Q)^(2-s)

def ratio (μ : Measure X) (s : ℝ) (P Q : Set X) : ℝ :=
  μ.real (P+Q)^s * μ.real (P ∩ Q)^(2-s) / (coeff s^d * μ.real P * μ.real Q)

theorem double_root (μ : Measure X) [μ.IsAddHaarMeasure] (hd : d ≠ 0)
    (hk : Window K) (hl : Window L) :
    2*root d (psi μ (K ∩ L)) ≤ root d (psi μ (K+L)) := by
  have he := Tilt.mono (μ:=μ) (hk.add hl).compact (double_subset K L)
  rw [Tilt.scale μ _ (by norm_num : (0:ℝ) < 2)] at he
  have h := root_mono d (mul_nonneg (by positivity) (Tilt.nonneg μ _)) he
  rwa [root_mul d (by positivity) (Tilt.nonneg μ _),pow_root hd (by norm_num : (0:ℝ) ≤ 2)] at h

theorem all_fixed_iff (μ : Measure X) [μ.IsAddHaarMeasure] (hd : d ≠ 0)
    (hk : Window K) (hl : Window L) :
    Optimized μ K L ↔ ∀ s ∈ Ioo (1:ℝ) 2, Fixed μ s K L :=
  family_iff hd (psi_pos μ (hk.inter hl)) (psi_pos μ (hk.add hl))
    (psi_pos μ hk) (psi_pos μ hl) (double_root μ hd hk hl)

theorem failure_at_one_exponent (h : ¬TheoremB) :
    ∃ (e : ℕ) (_ : 0 < e) (P Q : Set (Rn e)) (s : ℝ),
      Window P ∧ Window Q ∧ s ∈ Ioo (1:ℝ) 2 ∧ ¬Fixed volume s P Q := by
  by_contra! hn
  apply h
  intro n h₀ P Q hp hq
  have hd : Module.finrank ℝ (Rn n) ≠ 0 := by
    rwa [finrank_euclideanSpace_fin,← Nat.pos_iff_ne_zero]
  have hw := (all_fixed_iff volume hd hp.window hq.window).mpr
    (fun s hs => hn n h₀ P Q s hp.window hq.window hs)
  unfold Optimized at hw
  rw [finrank_euclideanSpace_fin] at hw
  exact ⟨psi_pos volume (hp.window.inter hq.window),hw⟩

variable {s : ℝ}

omit [FiniteDimensional ℝ X] [BorelSpace X] in
theorem ratio_pos (μ : Measure X) [μ.IsAddHaarMeasure]
    (hs : 1 < s) (hk : Window K) (hl : Window L) : 0 < ratio μ s K L :=
  div_pos (mul_pos (Real.rpow_pos_of_pos ((hk.add hl).pos μ) _)
    (Real.rpow_pos_of_pos ((hk.inter hl).pos μ) _))
    (mul_pos (mul_pos (pow_pos (coeff_pos hs) _) (hk.pos μ)) (hl.pos μ))

omit [FiniteDimensional ℝ X] [BorelSpace X] in
theorem one_le_ratio (μ : Measure X) [μ.IsAddHaarMeasure]
    (hs : 1 < s) (hk : Window K) (hl : Window L) :
    1 ≤ ratio μ s K L ↔ coeff s^d * μ.real K * μ.real L ≤
      μ.real (K+L)^s * μ.real (K ∩ L)^(2-s) := by
  rw [ratio,one_le_div₀ (mul_pos (mul_pos (pow_pos (coeff_pos hs) _) (hk.pos μ)) (hl.pos μ))]

omit [FiniteDimensional ℝ X] [BorelSpace X] in
theorem violation (μ : Measure X) [μ.IsAddHaarMeasure] (hd : d ≠ 0)
    (hs : s ∈ Ioo (1:ℝ) 2) (hk : Window K) (hl : Window L) (h : ratio μ s K L < 1) :
    root d (μ.real (K+L)) < rhs d (μ.real K) (μ.real L) (μ.real (K ∩ L)) := by
  by_contra! hn
  have hi := (hk.inter hl).pos μ
  refine h.not_ge ((one_le_ratio μ hs.1 hk hl).mpr ?_)
  exact (family_iff hd hi ((hk.add hl).pos μ) (hk.pos μ) (hl.pos μ)
    (denominator hi (measureReal_mono inter_subset_left hk.compact.measure_lt_top.ne)
      (measureReal_mono inter_subset_right hl.compact.measure_lt_top.ne) hn)).mp hn s hs

end Paper
end
