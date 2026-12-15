module

public import Paper.TensorMean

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

/-! ## Differentiating a rotating average under a local Lipschitz bound -/

variable [FiniteDimensional ℝ E]

set_option maxHeartbeats 350000 in
theorem smear_derivative (hc : ∀ u ≠ (0:X), ContinuousAt F u)
    (hl : ∀ y z : X, y ≠ 0 → ‖z‖ = ‖x‖ → ‖F y-F z‖ ≤ C * ‖y-z‖)
    (hx : x ≠ 0) (hh : ∀ᵐ g ∂law X, DifferentiableAt ℝ F (act g⁻¹ x)) (n : ℕ) :
    fderiv ℝ (T.smear e n F) x = T.step.smear e n (fderiv ℝ F) x := by
  let f (y : X) (g : GroupOf X) := kernel e n g • T.spin F y g
  let f' (g : GroupOf X) := kernel e n g • T.step.spin (fderiv ℝ F) x g
  have hf (y : X) (hy : y ≠ 0) : Continuous (f y) :=
    (kernel_cont e n).smul (T.spin_cont hc hy)
  have hi := (hf x hx).integrable_of_hasCompactSupport (μ:=law X)
    (HasCompactSupport.of_compactSpace _)
  have hm₀ := (T.step.spin_meas (measurable_fderiv ℝ F)).comp
    ((measurable_const (a:=x)).prodMk (measurable_id (α:=GroupOf X)))
  have hm : Measurable f' := (kernel_cont e n).measurable.smul hm₀
  suffices hd : HasFDerivAt (fun y => ∫ g, f y g ∂law X) (∫ g, f' g ∂law X) x from hd.fderiv
  refine (hasFDerivAt_integral_of_dominated_loc_of_lip' (𝕜:=ℝ) (μ:=law X) (F:=f) (F':=f')
    (bound:=fun g => kernel e n g * C) (x₀:=x)
    (s:={y | y ≠ 0}) (eventually_ne_nhds hx)
    (fun y hy => (hf _ hy).aestronglyMeasurable) hi hm.aestronglyMeasurable ?_
    ((Rotations.integrable (kernel_cont e n)).mul_const C) ?_).2
  · filter_upwards with g
    intro y hy
    unfold f spin
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (kernel_pos e n g).le,← map_sub,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (kernel_pos e n g).le
    refine (T.bound _ _).trans ?_
    have hn : act g⁻¹ y ≠ 0 :=
      norm_ne_zero_iff.mp ((act_norm _ _).trans_ne (norm_ne_zero_iff.mpr hy))
    have h := hl _ _ hn (act_norm g⁻¹ x)
    rwa [← map_sub,act_norm] at h
  filter_upwards [hh] with g hg
  exact (T.spin_deriv (x:=x) (F:=F) (g:=g) hg).const_smul (kernel e n g)

theorem ae_rotated {P : X → Prop} (hm : MeasurableSet {x | P x}) (hp : ∀ᵐ x ∂directions X, P x) :
    ∀ᵐ x ∂directions X, ∀ᵐ g ∂law X, P (act g⁻¹ x) := by
  have hc : Continuous fun z : X × GroupOf X => act z.2⁻¹ z.1 :=
    (act_cont.comp continuous_snd.inv).clm_apply continuous_fst
  have hs : MeasurableSet {z : X × GroupOf X | P (act z.2⁻¹ z.1)} := hm.preimage hc.measurable
  exact (Measure.ae_ae_comm (p:=fun x g => P (act g⁻¹ x)) hs).mpr
    (Eventually.of_forall fun g => (preserves g⁻¹).quasiMeasurePreserving.ae hp)

end Twist
end RegularGauge
end Sections
end Paper
end
