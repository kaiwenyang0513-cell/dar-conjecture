module

public import Paper.TransferTransport
public import Paper.TrivialTransport

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Triangle
open Cells
open Real Scalar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S F G : Set E} {f g h : E → ℝ} {x y : E} {u v t r a b c : ℝ} {k : ℕ}

/-! ## The two triangular maps, in the same coordinate order -/

theorem coordinates (k : ℕ) : Couplings (volume : Measure (Fin k → ℝ)) k := by
  induction k with
  | zero => exact zero _
  | succ k ih =>
    let e : (Fin (k+1) → ℝ) ≃L[ℝ] ((Fin k → ℝ) × ℝ) :=
      ContinuousLinearEquiv.ofFinrankEq (by
        rw [Module.finrank_prod,Module.finrank_pi,Module.finrank_pi,Module.finrank_self,
          Fintype.card_fin,Fintype.card_fin])
    exact transfer e _ (product_step ih)

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The joint density identities are pointwise on the source, and
substitution is valid for every nonnegative measurable test function. -/
theorem knothe : Couplings μ (Module.finrank ℝ E) := by
  let e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_pi,Fintype.card_fin])
  exact transfer e μ (coordinates _)

variable {μ} {Y : Plan S F f g k} {Z : Plan S G f h k}

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem Substitute.bound (hsub : Substitute Y Z μ) (hs : IsOpen S) {D : Set E}
    (hd : IsOpen D) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hp : 0 < a+b+c)
    (hm : MapsTo (mix Y Z a b c) S D) {H : E → ℝ}
    (hH : ContinuousOn H D) (hpos : ∀ x ∈ D, 0 ≤ H x) (hi : IntegrableOn H D μ) :
    let K := fun x => H (mix Y Z a b c x) * jac Y Z a b c x
    IntegrableOn K S μ ∧ ∫ x in S, K x ∂μ ≤ ∫ y in D, H y ∂μ := by
  classical
  let K := fun x => H (mix Y Z a b c x) * jac Y Z a b c x
  have hk : ContinuousOn K S :=
    (hH.comp (mix_cont Y Z a b c) hm).mul (jac_cont Y Z a b c)
  have hk' : 0 ≤ᵐ[μ.restrict S] K := (ae_restrict_mem hs.measurableSet).mono
    fun _ hx => mul_nonneg (hpos _ (hm hx)) (jac_nonneg Y Z ha hb hc hx)
  have hmeas : Measurable (D.indicator H) := by
    rw [← Set.piecewise_eq_indicator]
    exact hH.measurable_piecewise continuousOn_const hd.measurableSet
  have hu := hsub a b c ha hb hc hp _ hmeas.ennreal_ofReal
  have ht : (∫⁻ x in S, ENNReal.ofReal (K x) ∂μ) ≤ ∫⁻ y in D, ENNReal.ofReal (H y) ∂μ := by
    apply le_trans _ (hu.trans_eq _)
    · apply setLIntegral_mono' hs.measurableSet
      intro x hx
      dsimp only [K]
      rw [Set.indicator_of_mem (hm hx),ENNReal.ofReal_mul (hpos _ (hm hx)),mul_comm]
    · rw [← lintegral_indicator hd.measurableSet]
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ D <;> simp [hx]
  have hh : 0 ≤ᵐ[μ.restrict D] H := (ae_restrict_mem hd.measurableSet).mono fun _ hx => hpos _ hx
  have hn := (hasFiniteIntegral_iff_ofReal hh).mp hi.hasFiniteIntegral
  have ik : Integrable K (μ.restrict S) := ⟨hk.aestronglyMeasurable hs.measurableSet,
    (hasFiniteIntegral_iff_ofReal hk').mpr (ht.trans_lt hn)⟩
  refine ⟨ik,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hk' ik.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hh hi.aestronglyMeasurable]
  exact ENNReal.toReal_mono hn.ne ht

end Triangle
end Paper
end
