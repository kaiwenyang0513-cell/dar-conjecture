module

public import Paper.ChartComparison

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

namespace FaceGrowth
open Cells Compound Label Area
variable [Nontrivial X] {s γ ε t : ℝ} {p : ℕ} {P Q R : Set X} {N : ℕ} [NeZero N]
    {U : Rotation X N}

/-! ## Integrating the section estimates in the normal

The sum and the integrals take extended nonnegative values.
In particular, no integrability of the given form is needed. -/

/-- A chart at one normal, with the fixed weight and the coordinates of
the test form after applying the exterior map of H. -/
structure SectionTest (K L : Set X) (u : X) (p : ℕ) where
  k : ℕ
  m : ℕ
  C : let σ := common K L (K+L)
      Chart (EuclideanSpace ℝ (Fin k)) (Fin m) L
        (fiber σ K u) (fiber σ L u) (fiber σ (K+L) u)
  weight : ℝ≥0∞
  ω : Idx (Fin m) p → ℝ

abbrev Pieces (K L : Set X) (p : ℕ) :=
  ℕ → ∀ u : X, Option (SectionTest K L u p)

def portion (γ t : ℝ) {u : X} : Option (SectionTest K L u p) → ℝ≥0∞
  | none => 0
  | some R => R.weight * ENNReal.ofReal (R.C.integral γ t R.ω)

def normalSum (W : Pieces K L p) (γ t : ℝ) :=
  ∑' i, ∫⁻ u, portion γ t (W i u) ∂common K L (K+L)

omit [Nontrivial X] in
theorem gain_pos (H : Extremal U s P Q) (h : Admissible U P Q R s γ ε)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    0 < Growth.gain (d-1-p) (margin s P Q) γ t := by
  have hγ := zero_lt_one.trans h.dilation
  have hδ := H.margin_pos
  have h₀ := ht.1
  have h₁ := sub_pos.mpr ht.2
  unfold Growth.gain
  positivity

theorem sum_growth (H : Extremal U s P Q) (h : Admissible U P Q R s γ ε)
    (hp : p < d-1) (ht : t ∈ Ioo (0:ℝ) 1)
    (W : Pieces (primeLeft P R s ε) (secondBody Q R ε) p) :
    ENNReal.ofReal (Growth.gain (d-1-p) (margin s P Q) γ t) * normalSum W γ 0 ≤
      normalSum W γ t := by
  rw [normalSum,normalSum,← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [proposition_4_2 H h] with u hu
  cases W i u with
  | none => simp [portion]
  | some A =>
    have he := A.C.growth H (h.bodies H).windows.2.convex hu
      (zero_lt_one.trans h.dilation) ht hp A.ω
    have hh := ENNReal.ofReal_le_ofReal he
    rw [ENNReal.ofReal_mul (gain_pos (p:=p) H h ht).le] at hh
    rw [portion,portion,mul_left_comm]
    exact mul_le_mul_right hh _

/-- The simultaneous strict growth assertion in section coordinates.
The input is the normal decomposition of the form integral. -/
theorem strict_sum_growth (H : Extremal U s P Q) (h : Admissible U P Q R s γ ε)
    (hp : p < d-1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 1 < Growth.gain (d-1-p) (margin s P Q) γ t ∧
      ∀ W : Pieces (primeLeft P R s ε) (secondBody Q R ε) p,
        ENNReal.ofReal (Growth.gain (d-1-p) (margin s P Q) γ t) * normalSum W γ 0 ≤
          normalSum W γ t := by
  filter_upwards [Growth.strict_for_degree h (Nat.sub_le (d-1) p),Ioo_mem_nhdsGT
    (zero_lt_one : (0:ℝ)<1)] with t h₁ h₂
  exact ⟨h₁,sum_growth H h hp h₂⟩

end FaceGrowth
end Paper
end
