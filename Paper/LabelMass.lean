module

public import Paper.CellCover

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Cells
open Real Scalar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} {L : ι → E →L[ℝ] ℝ} {a b : ι → ℝ} {i j : ι} {x y : E}
    {r s : ℝ} {S : Set E}

/-! ## Continuity and coercive bounds for the two label-matching problems -/

variable [Fintype ι] [Nonempty ι]

theorem peak_comparison (hr : 0 < r) (L : ι → E →L[ℝ] ℝ) (a b : ι → ℝ) (x : E) :
    peak r L b x ≤ exp (r*‖b-a‖) * peak r L a x := by
  refine Finset.sup'_le _ _ fun i _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (peak_ge _ _ _ _ i) (exp_pos _).le)
  rw [← exp_add,exp_le_exp,← mul_add]
  apply mul_le_mul_of_nonneg_left _ hr.le
  have he : b i-a i ≤ ‖b-a‖ := (le_abs_self _).trans (norm_le_pi_norm (b-a) i)
  linarith

variable [MeasurableSpace E] [BorelSpace E] {ν : Measure E}

def mass (ν : Measure E) (r : ℝ) (L : ι → E →L[ℝ] ℝ) (a : ι → ℝ) :=
  ∫ x, peak r L a x ∂ν

theorem peak_integrable (hr : 0 < r) (h : Integrable (peak r L 0) ν) (a : ι → ℝ) :
    Integrable (peak r L a) ν := by
  apply (h.const_mul (exp (r*‖a-0‖))).mono_nonneg (peak_cont _ _ _).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => (peak_pos _ _ _ _).le
  · exact Eventually.of_forall (peak_comparison hr L 0 a)

theorem mass_compare (hr : 0 < r) (h : Integrable (peak r L 0) ν) (a b : ι → ℝ) :
    mass ν r L b ≤ exp (r*‖b-a‖)*mass ν r L a := by
  rw [mass,mass,← integral_const_mul]
  exact integral_mono (peak_integrable hr h b) ((peak_integrable hr h a).const_mul _)
    (peak_comparison hr L a b)

theorem mass_cont (hr : 0 < r) (h : Integrable (peak r L 0) ν) :
    Continuous (mass ν r L) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  have hl : Continuous (fun b => exp (-(r*‖a-b‖)) * mass ν r L a) := by fun_prop
  have hu : Continuous (fun b => exp (r*‖b-a‖) * mass ν r L a) := by fun_prop
  have he (b) : exp (-(r*‖a-b‖)) * mass ν r L a ≤ mass ν r L b := by
    rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)]
    exact mass_compare hr h b a
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le _ _ he (mass_compare hr h a)
  · simpa using hl.tendsto a
  · simpa using hu.tendsto a

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] in
theorem integral_positive {f : E → ℝ} (hν : ν ≠ 0) (hf : Integrable f ν)
    (hp : ∀ x, 0 < f x) : 0 < ∫ x, f x ∂ν := by
  apply (integral_pos_iff_support_of_nonneg (fun x => (hp x).le) hf).mpr
  have he : Function.support f = Set.univ :=
    Set.eq_univ_of_forall fun x => (hp x).ne'
  rw [he]
  exact Measure.measure_univ_pos.mpr hν

theorem mass_pos (hr : 0 < r) (hν : ν ≠ 0) (h : Integrable (peak r L 0) ν) (a : ι → ℝ) :
    0 < mass ν r L a := integral_positive hν (peak_integrable hr h a) (peak_pos _ _ _)

theorem coordinate_upper (hr : 0 < r) (hν : ν ≠ 0) (h : Integrable (peak r L 0) ν) (i : ι) :
    ∃ u : ℝ, ∀ a, mass ν r L a ≤ mass ν r L 0 → a i ≤ u := by
  let f := fun x => exp (r*L i x)
  have hi : Integrable f ν := by
    apply h.mono_nonneg (by apply Continuous.aestronglyMeasurable; fun_prop)
      (Eventually.of_forall fun _ => (exp_pos _).le)
    exact Eventually.of_forall fun x => by simpa only [Pi.zero_apply,add_zero] using peak_ge r L 0 x i
  have hp := integral_positive hν hi (fun _ => exp_pos _)
  refine ⟨log (mass ν r L 0 / ∫ x, f x ∂ν)/r,fun a ha => ?_⟩
  rw [le_div_iff₀' hr,← exp_le_exp,exp_log (div_pos (mass_pos hr hν h _) hp),le_div_iff₀ hp,
    ← integral_const_mul]
  refine le_trans (integral_mono (hi.const_mul _) (peak_integrable hr h a) ?_) ha
  intro x
  dsimp only [f]
  rw [← exp_add,← mul_add,add_comm (a i)]
  exact peak_ge r L a x i

end Cells
end Paper
end
