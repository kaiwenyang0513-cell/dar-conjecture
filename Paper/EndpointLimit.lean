module

public import Paper.NormalSum
public import Paper.Attainment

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

/-! ## The endpoint argument of §8

The weak-limit upper estimate is used at one good time for finiteness
and then almost everywhere for the comparison at the right endpoint. -/

open Growth
variable {T H₀ : ℝ}

def WeakBound (W : Pieces K L p) (l : ℕ) (γ T H₀ : ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ioo 0 T),
    normalSum W γ t ≤ ENNReal.ofReal (((1-t)/(1-T))^l * H₀)

theorem finite_initial (H : Extremal U s P Q) (h : Admissible U P Q R s γ ε)
    (hp : p < d-1) (ht : T ∈ Ioo (0:ℝ) 1)
    {W : Pieces (primeLeft P R s ε) (secondBody Q R ε) p}
    (hu : WeakBound W (d-1-p) γ T H₀) : normalSum W γ 0 ≠ ∞ := by
  obtain ⟨t,ht',hm⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr ht.1)).ne' hu
  have hi : t ∈ Ioo (0:ℝ) 1 := ⟨ht'.1,ht'.2.trans ht.2⟩
  have hh := (sum_growth H h hp hi W).trans hm
  intro he
  rw [he,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (gain_pos (p:=p) H h hi)).ne'] at hh
  exact ENNReal.ofReal_ne_top (top_unique hh)

theorem endpoint (H : Extremal U s P Q) (h : Admissible U P Q R s γ ε)
    (hp : p < d-1) (ht : T ∈ Ioo (0:ℝ) 1) (hh : 0 < H₀)
    {W : Pieces (primeLeft P R s ε) (secondBody Q R ε) p}
    (hu : WeakBound W (d-1-p) γ T H₀)
    (hi : normalSum W γ 0 ≠ ∞ → ENNReal.ofReal H₀ ≤ normalSum W γ 0) :
    gain (d-1-p) (margin s P Q) γ T ≤ 1 := by
  have hb := hi (finite_initial H h hp ht hu)
  apply end_limit ht hh
  filter_upwards [hu,ae_restrict_mem measurableSet_Ioo] with t h₁ h₂
  have he : t ∈ Ioo (0:ℝ) 1 := ⟨h₂.1,h₂.2.trans ht.2⟩
  have hy := (mul_le_mul_right hb _).trans ((sum_growth H h hp he W).trans h₁)
  have hy' := sub_pos.mpr he.2
  have hz := sub_pos.mpr ht.2
  rw [← ENNReal.ofReal_mul (gain_pos (p:=p) H h he).le] at hy
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hy

/-- These are the two comparisons that the closed-limit and
initial-class arguments have to produce, in the chart representation. -/
def LimitInequalities (K L : Set X) (p : ℕ) (γ T : ℝ) : Prop :=
  ∃ (W : Pieces K L p) (H₀ : ℝ), 0 < H₀ ∧ WeakBound W (d-1-p) γ T H₀ ∧
    (normalSum W γ 0 ≠ ∞ → ENNReal.ofReal H₀ ≤ normalSum W γ 0)

theorem exclude_limits (H : Extremal U s P Q) (h : Admissible U P Q R s γ ε)
    (hp : p < d-1) :
    ∀ᶠ T in 𝓝[>] (0:ℝ),
      ¬ LimitInequalities (primeLeft P R s ε) (secondBody Q R ε) p γ T := by
  filter_upwards [strict_for_degree h (Nat.sub_le (d-1) p),Ioo_mem_nhdsGT
    (zero_lt_one : (0:ℝ)<1)] with T hg ht
  rintro ⟨W,H₀,hh,hu,hi⟩
  exact hg.not_ge (endpoint H h hp ht hh hu hi)

end FaceGrowth
end Paper
end
