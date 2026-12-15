module

public import Paper.Divergence
public import Paper.Localize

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

open Area
variable [Nontrivial X] {φ : X → ℝ} {A : Set X}

/-! ## Order of finite Borel measures from continuous tests -/

section
omit [Nontrivial X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [μ.IsAddHaarMeasure]
variable {ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem order_of_tests (h : ∀ φ : X → ℝ, Continuous φ → (∀ u, 0 ≤ φ u) →
    (∫ u, φ u ∂μ) ≤ ∫ u, φ u ∂ν) : μ ≤ ν := by
  apply Measure.le_iff.mpr
  intro S hS
  rw [hS.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top μ S)]
  refine iSup_le fun C => iSup_le fun hC => iSup_le fun hc => ?_
  have ht := Area.test_closed (integrable_const (μ:=μ) (1:ℝ)) (integrable_const (μ:=ν) (1:ℝ))
    (fun w hw hb => by simpa only [mul_one] using h w hw (fun x => (hb x).1)) hc
  simp only [setIntegral_const,smul_eq_mul,mul_one,measureReal_def] at ht
  exact ((ENNReal.toReal_le_toReal (measure_ne_top μ C) (measure_ne_top ν C)).mp ht).trans
    (measure_mono hC)

theorem eq_of_tests (h : ∀ φ : X → ℝ, Continuous φ → (∀ u, 0 ≤ φ u) →
    (∫ u, φ u ∂μ) = ∫ u, φ u ∂ν) : μ = ν :=
  le_antisymm (order_of_tests (fun φ hc hn => (h φ hc hn).le))
    (order_of_tests (fun φ hc hn => (h φ hc hn).ge))

end

theorem normal_scaled (hd : Window D) (hr : 0 < r) :
    ENNReal.ofReal r • normalLaw (r • D) = normalLaw D := by
  have := normal_finite hd
  have := normal_finite (hd.smul hr)
  have : IsFiniteMeasure (ENNReal.ofReal r • normalLaw (r • D)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  refine eq_of_tests fun φ hc _ => ?_
  rw [integral_smul_measure,ENNReal.toReal_ofReal hr.le,smul_eq_mul,law_scale hd hr hc]

theorem cone_scaled (hd : Window D) (hr : 0 < r) : coneLaw (r • D) = coneLaw D := by
  have := cone_finite hd
  have := cone_finite (hd.smul hr)
  refine eq_of_tests fun φ hc _ => ?_
  rw [cone_integral (hd.smul hr),cone_integral hd,
    ← law_scale hd hr (φ:=fun u => ht D u * φ u) (hd.continuous.mul hc),← integral_const_mul]
  simp only [Face.height_scale hd.toSolid hr.le,mul_assoc]

end Equality

end Paper
end
