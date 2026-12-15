module

public import Paper.TensorIntegral

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

open ConvexVol.Radial Metric SupportSets CutFamily
open scoped ContDiff
namespace Sections
namespace RegularGauge
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {K L D : Set X} {u v x y : X} {s t r : ℝ}
variable {a b c d M C B η δ : ℝ} {z : X}

open Rotations
variable {I : Type*} [Fintype I] (e : OrthonormalBasis I ℝ X)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : X → E} {g : GroupOf X} {n : ℕ}

namespace Twist
variable (T : Twist X E)

variable [MeasurableSpace X] [BorelSpace X]

variable [Nontrivial X] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ## Strong convergence and a common subsequence for all tensor entries -/

omit [Nontrivial X] in
theorem smear_meas (hf : Measurable F) (n : ℕ) : Measurable (T.smear e n F) := by
  have hm := (((kernel_cont e n).measurable.comp (measurable_snd (α:=X))).smul
    (T.spin_meas hf))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem integral_error (hf : Measurable F) (hC : ∀ x, ‖x‖ = 1 → ‖F x‖ ≤ C) (n : ℕ) :
    Integrable (T.smear e n F - F) (directions X) ∧
      (∫ x, ‖(T.smear e n F - F) x‖ ∂directions X) ≤ mean e n (T.distance F) := by
  let H (x : X) (g : GroupOf X) := kernel e n g * ‖T.spin F x g - F x‖
  have hm : Measurable (Function.uncurry H) :=
    ((kernel_cont e n).measurable.comp measurable_snd).mul
      (((T.spin_meas hf).sub (hf.comp measurable_fst)).norm)
  have hi : Integrable (Function.uncurry H) ((directions X).prod (law X)) := by
    apply (((Rotations.integrable (kernel_cont e n)).mul_const (C+C)).comp_snd
      (directions X)).mono' hm.aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (unit_ae (X:=X))] with z hz
    change ‖kernel e n z.2 * ‖T.spin F z.1 z.2 - F z.1‖‖ ≤ kernel e n z.2 * (C+C)
    rw [Real.norm_of_nonneg (mul_nonneg (kernel_pos e _ _).le (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add ((T.bound _ _).trans (hC _ ((act_norm _ _).trans hz))) (hC _ hz)))
      (kernel_pos e _ _).le
  have hj : Integrable (fun x => ∫ g, H x g ∂law X) (directions X) := hi.integral_prod_left
  have hb : ∀ᵐ x ∂directions X, ‖(T.smear e n F - F) x‖ ≤ ∫ g, H x g ∂law X :=
    unit_ae.mono fun x hx => T.smear_error e hf hC hx n
  have hh := hj.mono' ((T.smear_meas e hf n).sub hf).aestronglyMeasurable hb
  refine ⟨hh,(integral_mono_ae hh.norm hj hb).trans_eq ?_⟩
  rw [integral_integral_swap (f:=H) hi]
  simp only [H,integral_const_mul,kernel,mul_assoc,mean,distance]

theorem smear_subsequence (hf : Measurable F) (hC : ∀ x, ‖x‖ = 1 → ‖F x‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂directions X,
      Tendsto (fun i => T.smear e (φ i) F x) atTop (𝓝 (F x)) := by
  have hi := Integrable.of_bound (μ:=directions X) hf.aestronglyMeasurable C
    (unit_ae.mono fun x hx => hC x hx)
  have hz := mean_zero e (T.distance_cont hi) (fun g => integral_nonneg fun _ => norm_nonneg _)
    (by simp [distance,spin,T.one,act_one])
  have ht : Tendsto (fun n => ∫ x, ‖(T.smear e n F - F) x‖ ∂directions X) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
      (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun n => (T.integral_error e hf hC n).2)
  apply TendstoInMeasure.exists_seq_tendsto_ae (f:=fun n => T.smear e n F)
  apply tendstoInMeasure_of_tendsto_eLpNorm (p:=1) one_ne_zero
  simpa only [eLpNorm_one_eq_lintegral_enorm (T.integral_error e hf hC _).1.aestronglyMeasurable,
    ofReal_integral_norm_eq_lintegral_enorm (T.integral_error e hf hC _).1,
    ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht

end Twist
end RegularGauge
end Sections
end Paper
end
