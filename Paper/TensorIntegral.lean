module

public import Paper.RotationContinuity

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

/-! ## Normalized rotation kernel and the associated integral -/

def kernel (n : ℕ) (g : GroupOf X) : ℝ :=
  (mass e n)⁻¹ * Rotations.weight e g ^ n

theorem kernel_cont (n : ℕ) : Continuous (kernel e n) :=
  continuous_const.mul ((Rotations.weight_cont e).pow n)

theorem kernel_pos (n : ℕ) (g : GroupOf X) : 0 < kernel e n g :=
  mul_pos (inv_pos.mpr (mass_pos e _)) (pow_pos (Rotations.weight_pos e g) _)

theorem kernel_int (n : ℕ) : ∫ g, kernel e n g ∂law X = 1 := by
  unfold kernel
  rw [integral_const_mul]
  exact inv_mul_cancel₀ (mass_pos e n).ne'

def smear (n : ℕ) (F : X → E) (x : X) :=
  ∫ g, kernel e n g • T.spin F x g ∂law X

theorem smear_scalar (n : ℕ) (f : X → ℝ) :
    (scalar X).smear e n f = avg e n f := by
  ext x
  simp only [smear,spin,scalar,ContinuousLinearMap.id_apply,smul_eq_mul,kernel,mul_assoc,
    integral_const_mul,avg]

variable [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

theorem spin_meas (hf : Measurable F) :
    Measurable (Function.uncurry (T.spin F)) := by
  have H : Continuous fun z : X × GroupOf X => act z.2⁻¹ z.1 :=
    (act_cont.comp continuous_snd.inv).clm_apply continuous_fst
  exact (continuous_fst.clm_apply continuous_snd).measurable.comp
    ((T.cont.comp continuous_snd).measurable.prodMk (hf.comp H.measurable))

theorem integrable_at (hf : Measurable F) (hC : ∀ x, ‖x‖ = 1 → ‖F x‖ ≤ C)
    (hx : ‖x‖ = 1) (n : ℕ) :
    Integrable (fun g => kernel e n g • T.spin F x g) (law X) := by
  refine ((Rotations.integrable (kernel_cont e n)).mul_const C).mono'
    (((kernel_cont e n).measurable.smul
      ((T.spin_meas hf).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable) ?_
  filter_upwards with g
  rw [norm_smul,Real.norm_of_nonneg (kernel_pos e n g).le]
  exact mul_le_mul_of_nonneg_left ((T.bound _ _).trans (hC _ ((act_norm _ _).trans hx)))
    (kernel_pos e n g).le

theorem smear_error (hf : Measurable F) (hC : ∀ x, ‖x‖ = 1 → ‖F x‖ ≤ C)
    (hx : ‖x‖ = 1) (n : ℕ) :
    ‖T.smear e n F x - F x‖ ≤ ∫ g, kernel e n g * ‖T.spin F x g - F x‖ ∂law X := by
  have he : (∫ g, kernel e n g • F x ∂law X) = F x := by
    rw [integral_smul_const,kernel_int,one_smul]
  have h := integral_sub (T.integrable_at e hf hC hx n)
    ((Rotations.integrable (kernel_cont e n)).smul_const (F x))
  rw [he] at h
  rw [smear,← h]
  apply (norm_integral_le_integral_norm _).trans_eq
  exact integral_congr_ae (Eventually.of_forall fun g => by
    dsimp only
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (kernel_pos e n g).le])

end Twist
end RegularGauge
end Sections
end Paper
end
