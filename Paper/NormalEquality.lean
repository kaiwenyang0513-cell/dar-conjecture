module

public import Paper.Balanced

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

/-! ## Equality of the three cone probabilities -/

theorem Pair.rescaled_upper (h : Pair s K L) (b : TheoremB) (hc : Continuous φ)
    (hn : ∀ u, 0 ≤ φ u) :
    (∫ u, φ u ∂normalLaw K) ≤ (∫ u, φ u ∂normalLaw (central s K L)) +
      (2-s)/(s-1) * (∫ u in active K L, φ u ∂normalLaw (central s K L)) := by
  have he := h.upper_test b hc hn
  have hr := h.parameter.1
  have hs := zero_lt_one.trans h.exponent.1
  rw [h.central_sum,h.central_inter b,law_scale h.central_window hs hc] at he
  have hv : (∫ u in active K L, φ u ∂normalLaw (central s K L)) =
      (s-1)*(∫ u in active K L, φ u ∂normalLaw ((s-1) • central s K L)) := by
    conv_lhs => rw [← normal_scaled h.central_window hr,Measure.restrict_smul,
      integral_smul_measure,ENNReal.toReal_ofReal hr.le,smul_eq_mul]
  rw [hv,← mul_assoc,div_mul_cancel₀ _ hr.ne']
  exact he

theorem Pair.cone_le (h : Pair s K L) (b : TheoremB) :
    coneLaw K ≤ coneLaw (central s K L) := by
  have := cone_finite h.left
  have := cone_finite h.central_window
  refine order_of_tests fun φ hc hn => ?_
  rw [cone_integral h.left,cone_integral h.central_window]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  let g := fun u => ht K u * φ u
  have hg : Continuous g := h.left.continuous.mul hc
  have hp := fun u => mul_nonneg (ht_nonneg h.left u) (hn u)
  refine (h.rescaled_upper b hg hp).trans ?_
  have hi := normal_int h.central_window hg
  have hm := (active_closed h.left h.right).measurableSet
  rw [← integral_indicator hm,← integral_const_mul,← integral_add hi
    ((hi.indicator hm).const_mul _)]
  refine integral_mono (hi.add ((hi.indicator hm).const_mul _)) (normal_int h.central_window
    (φ:=fun u => ht (central s K L) u * φ u) (h.central_window.continuous.mul hc)) (fun u => ?_)
  by_cases hu : u ∈ active K L
  · have ht : ht (K ∩ L) u = ht K u := hu
    rw [h.central_inter b,Face.height_scale h.central_window.toSolid h.parameter.1.le] at ht
    change g u + (2-s)/(s-1)* (active K L).indicator g u ≤ _
    rw [indicator_of_mem hu]
    unfold g
    rw [← ht]
    have hr := h.parameter.1
    apply le_of_eq
    field_simp
    ring
  change g u + (2-s)/(s-1)* (active K L).indicator g u ≤ _
  rw [indicator_of_notMem hu,mul_zero,add_zero]
  exact mul_le_mul_of_nonneg_right
    (ht_mono h.left.toSolid h.central_window.toSolid (h.left_subset b) u) (hn _)

theorem Pair.equal_cone (h : Pair s K L) (b : TheoremB) :
    coneLaw K = coneLaw (central s K L) := by
  have := cone_probability h.left
  have := cone_probability h.central_window
  exact Measure.eq_of_le_of_measure_univ_eq (h.cone_le b) (by simp)

theorem proposition_9_2 (b : TheoremB) (h : Pair s K L) :
    let D := central s K L
    K ∩ L = (s-1) • D ∧ coneLaw K = coneLaw D ∧ coneLaw L = coneLaw D := by
  refine ⟨h.central_inter b,h.equal_cone b,?_⟩
  rw [← central_symm]
  exact h.symm.equal_cone b

end Equality

end Paper
end
