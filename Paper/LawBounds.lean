module

public import Paper.Raise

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

/-! ## Upper and lower measure bounds -/

theorem Pair.upper (h : Pair s K L) (b : TheoremB) :
    normalLaw K ≤ ENNReal.ofReal s • normalLaw (K+L) +
      ENNReal.ofReal (2-s) • (normalLaw (K ∩ L)).restrict (active K L) := by
  have := normal_finite h.left
  have := normal_finite h.sum
  have := normal_finite h.inter
  have : IsFiniteMeasure (ENNReal.ofReal s • normalLaw (K+L)) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (ENNReal.ofReal (2-s) • (normalLaw (K ∩ L)).restrict (active K L)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  refine order_of_tests fun φ hc hn => ?_
  rw [integral_add_measure ((normal_int h.sum hc).smul_measure ENNReal.ofReal_ne_top)
    ((normal_int h.inter hc).integrableOn.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal (zero_lt_one.trans h.exponent.1).le,
    ENNReal.toReal_ofReal (sub_pos.mpr h.exponent.2).le]
  exact h.upper_test b hc hn

theorem Pair.upper_active (h : Pair s K L) (b : TheoremB) :
    ENNReal.ofReal (s-1) • (normalLaw (K ∩ L)).restrict (active K L) ≤ ENNReal.ofReal s • normalLaw (K+L) := by
  have := normal_finite h.sum
  have := normal_finite h.inter
  have : IsFiniteMeasure (ENNReal.ofReal s • normalLaw (K+L)) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (ENNReal.ofReal (s-1) • (normalLaw (K ∩ L)).restrict (active K L)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  refine order_of_tests fun φ hc hn => ?_
  rw [integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal (zero_lt_one.trans h.exponent.1).le,
    ENNReal.toReal_ofReal h.parameter.1.le,smul_eq_mul,smul_eq_mul]
  linarith only [h.lower_test b hc hn,h.upper_test b hc hn]

omit [Nontrivial X] [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [BorelSpace X] [μ.IsAddHaarMeasure] in
theorem glue {ν : Measure X} {B : Set X} (hA : MeasurableSet A)
    (hh : ∀ᵐ u ∂μ, u ∈ A ∪ B) (ha : μ.restrict A ≤ ν) (hb : μ.restrict B ≤ ν) :
    μ ≤ ν := by
  have h₁ := Measure.restrict_mono_measure ha A
  rw [Measure.restrict_restrict_of_subset Subset.rfl] at h₁
  have h₂ := Measure.restrict_mono_measure hb Aᶜ
  rw [Measure.restrict_restrict hA.compl] at h₂
  have hc : μ.restrict Aᶜ ≤ μ.restrict (Aᶜ ∩ B) := by
    apply Measure.restrict_mono_ae
    filter_upwards [hh] with u hu h
    exact ⟨h,hu.resolve_left h⟩
  have ht := add_le_add h₁ (hc.trans h₂)
  rwa [Measure.restrict_add_restrict_compl hA,Measure.restrict_add_restrict_compl hA] at ht

theorem Pair.compare (h : Pair s K L) (b : TheoremB) :
    ENNReal.ofReal (s-1) • normalLaw (K ∩ L) ≤ ENNReal.ofReal s • normalLaw (K+L) := by
  have h₁ := h.upper_active b
  have h₂ := h.symm.upper_active b
  rw [add_comm L K,inter_comm L K] at h₂
  apply glue (B:=active L K) (active_closed h.left h.right).measurableSet
  · exact Measure.ae_smul_measure (active_cover h.left h.right) _
  · rw [Measure.restrict_smul]
    exact h₁
  rw [Measure.restrict_smul]
  exact h₂

end Equality

end Paper
end
