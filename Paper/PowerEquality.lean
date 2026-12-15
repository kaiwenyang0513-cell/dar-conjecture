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

open SectionSpace WithLp
variable {N : ℕ} [NeZero N]

/-! ## Tensorization of equality and of the minimizing exponential -/

section
omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

omit [InnerProductSpace ℝ X] in
theorem copies_add (N : ℕ) [NeZero N] (P Q : Set X) :
    power N P + power N Q = power N (P+Q) := by
  ext x
  constructor
  · rintro ⟨y,hy,z,hz,rfl⟩ i
    exact add_mem_add (hy i) (hz i)
  intro hx
  choose y hy z hz he using fun i => mem_add.mp (hx i)
  refine ⟨toLp 2 y,hy,toLp 2 z,hz,?_⟩
  ext i
  exact he i

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] in
theorem copies_inter (N : ℕ) [NeZero N] (P Q : Set X) :
    power N P ∩ power N Q = power N (P ∩ Q) := by
  ext x
  exact ⟨fun h i => ⟨h.1 i,h.2 i⟩,fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩⟩

end

theorem factor_integral (hd : IsCompact D) (F : ZMod N → X → ℝ) :
    (∫ x in power N D, ∏ i, F i (x i)) = ∏ i, ∫ y in D, F i y := by
  have he (x : Slots X N) :
      (power N D).indicator (fun x => ∏ i, F i (x i)) x = ∏ i, D.indicator (F i) (x i) := by
    by_cases hx : x ∈ power N D
    · rw [indicator_of_mem hx]
      exact Finset.prod_congr rfl (fun i _ => (indicator_of_mem (hx i) _).symm)
    rw [indicator_of_notMem hx]
    obtain ⟨i,hi⟩ := not_forall.mp hx
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  rw [← integral_indicator (compact_power N hd).measurableSet]
  simp_rw [he]
  rw [independent (fun i => D.indicator (F i))]
  simp_rw [integral_indicator hd.measurableSet]

theorem power_mass (hd : IsCompact D) (a : Slots X N) :
    Tilt.mass volume (power N D) a = ∏ i, Tilt.mass volume D (a i) := by
  simp only [Tilt.mass,PiLp.inner_apply,exp_sum]
  exact factor_integral hd (fun i y => exp ⟪a i,y⟫)

theorem diagonal_mass (N : ℕ) [NeZero N] (hd : Window D) :
    Tilt.mass volume (power N D) (diagonal N (tilt volume D)) = psi volume D ^ N := by
  rw [power_mass hd.compact]
  simp only [SectionSpace.diagonal,ofLp_toLp,(best_tilt volume hd).best,Finset.prod_const,
    Finset.card_univ,ZMod.card]

theorem power_psi (N : ℕ) [NeZero N] (hd : Window D) :
    psi volume (power N D) = psi volume D ^ N := by
  apply le_antisymm ((le_tilt _ _ _).trans_eq (diagonal_mass N hd))
  apply le_ciInf
  intro a
  change _ ≤ Tilt.mass volume (power N D) a
  rw [power_mass hd.compact,show psi volume D ^ N = ∏ _i : ZMod N, psi volume D by
    rw [Finset.prod_const,Finset.card_univ,ZMod.card]]
  exact Finset.prod_le_prod₀ (fun i _ => Tilt.nonneg _ _) (fun i _ => le_tilt _ _ _)

theorem power_tilt (N : ℕ) [NeZero N] (hd : Window D) :
    tilt volume (power N D) = diagonal N (tilt volume D) :=
  (best_tilt _ (power_window N hd)).unique
    ⟨power_window N hd,(diagonal_mass N hd).trans (power_psi N hd).symm⟩

theorem Pair.copies (h : Pair s P Q) (N : ℕ) [NeZero N] :
    Pair s (power N P) (power N Q) := by
  refine ⟨power_window N h.left,power_window N h.right,h.exponent,?_⟩
  rw [copies_add,copies_inter,power_psi N h.sum,power_psi N h.inter,
    power_psi N h.left,power_psi N h.right,rank_product]
  have he := congrArg (fun x : ℝ => x^N) h.exact_value
  simp only [mul_pow,← pow_mul,← rpow_mul_natCast (Tilt.nonneg _ _)] at he
  rw [← rpow_natCast_mul (Tilt.nonneg _ _),← rpow_natCast_mul (Tilt.nonneg _ _),
    mul_comm N d,mul_comm (N:ℝ) s,mul_comm (N:ℝ) (2-s)]
  exact he

end Equality

end Paper
end
