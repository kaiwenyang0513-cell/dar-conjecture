module

public import Paper.OptimalVariation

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

open ConvexVol.Radial Metric SupportSets CutFamily Sections
namespace Area
variable [Nontrivial X] {u x y z : X} {t s a b c r : ℝ}

open Equality
variable {φ : X → ℝ} {σ τ : Measure X}

variable [IsFiniteMeasure σ] [IsFiniteMeasure τ]

/-! ## The maximizing body's surface area measure -/

namespace Maximizer
variable (h : Maximizer σ a D)
include h

theorem upper (hs : OnSphere σ) (ha : 0 < a) (hc : Continuous φ) :
    (∫ u, φ u ∂marginal D) ≤ ((d:ℝ)*volume.real D/a) * ∫ u, φ u ∂σ := by
  let v := (∫ u, φ u ∂σ)/a
  have hg := ((((hasDerivAt_id' (0:ℝ)).mul_const v).const_add 1).pow d).mul_const (volume.real D)
  simp only [one_mul,zero_mul,add_zero,one_pow,mul_one,Pi.pow_apply] at hg
  have he : (d:ℝ) * v * volume.real D = ((d:ℝ)*volume.real D/a) * ∫ u, φ u ∂σ := by
    unfold v
    ring
  rw [← he]
  apply slope_le (first h.toWindow hc) hg.hasDerivWithinAt
  · simp only [raised_zero,zero_mul,add_zero,one_pow,one_mul]
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < 1 + t*v := by
    exact mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_const (show Continuous (fun t : ℝ => 1+t*v) by fun_prop)).mem_nhds
        (show 0 < 1+(0:ℝ)*v by simp))
  filter_upwards [hp,(Test.direction (-φ) hc.neg).eventual_window h.toWindow] with t ht hw
  apply h.comparison (show Window (raised h.toWindow hc t) from hw) ht
  apply (h.support_estimate hs hc hw).trans_eq
  unfold v
  rw [add_mul,one_mul,mul_assoc,div_mul_cancel₀ _ ha.ne']

theorem law_eq (hs : OnSphere σ) (ha : 0 < a) :
    marginal D = ENNReal.ofReal ((d:ℝ)*volume.real D/a) • σ := by
  have hp : 0 ≤ (d:ℝ)*volume.real D/a :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) ha.le
  have : IsFiniteMeasure (ENNReal.ofReal ((d:ℝ)*volume.real D/a) • σ) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  rw [integral_smul_measure,ENNReal.toReal_ofReal hp,smul_eq_mul]
  refine (h.upper hs ha f.continuous).antisymm ?_
  have hl := h.upper hs ha (show Continuous (-(f : X → ℝ)) from f.continuous.neg)
  simpa only [Pi.neg_apply,integral_neg,mul_neg,neg_le_neg_iff] using! hl

end Maximizer

theorem prescribed (hs : OnSphere σ) (hb : Balanced σ) (hc : 0 < c) (hw : Width σ c)
    (hk : Window K) : ∃ D, Window D ∧ work σ D ≤ work σ K ∧
      volume.real K ≤ volume.real D ∧
      marginal D = ENNReal.ofReal ((d:ℝ)*volume.real D/work σ K) • σ := by
  obtain ⟨D,h⟩ := maximize hs hb hc hw hk
  exact ⟨D,h.toWindow,h.allowed,h.largest K hk le_rfl,
    h.law_eq hs (positive_work hs hc hw hk)⟩

end Area

end Paper
end
