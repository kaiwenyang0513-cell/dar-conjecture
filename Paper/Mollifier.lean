module

public import Paper.Circular
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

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

namespace Plane

/-! ## Circular mollification

The angular function is regarded as a periodic function of a real
variable. We convolve with a positive normalized bump of shrinking
support. The second-difference comparison commutes with convolution.
-/

open scoped ContDiff Convolution
open ContinuousLinearMap Real

def bump (n : ℕ) : ContDiffBump (0:ℝ) :=
  ⟨(1/(n+1:ℝ))/2,1/(n+1:ℝ),half_pos (by positivity),half_lt_self (by positivity)⟩

def smooth (n : ℕ) (f : ℝ → ℝ) : ℝ → ℝ :=
  ((bump n).normed volume ⋆[lsmul ℝ ℝ, volume] f)

variable {f : ℝ → ℝ}

theorem smooth_iff (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    smooth n f x = ∫ t, (bump n).normed volume t * f (x-t) := by
  rw [smooth,convolution_def]
  simp only [lsmul_apply,smul_eq_mul]

theorem smooth_C2 (n : ℕ) (hf : Continuous f) : ContDiff ℝ 2 (smooth n f) := by
  exact (bump n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
    ((bump n).contDiff_normed (n:=2)) hf.locallyIntegrable

theorem smooth_integrable (n : ℕ) (hf : Continuous f) (x : ℝ) :
    Integrable (fun t => (bump n).normed volume t * f (x-t)) volume := by
  have h : ContDiff ℝ 2 ((bump n).normed volume) := (bump n).contDiff_normed (n:=2)
  exact (h.continuous.mul (hf.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
    (bump n).hasCompactSupport_normed.mul_right

theorem smooth_uniform (hf : UniformContinuous f) :
    TendstoUniformly (fun n => smooth n f) f atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp hf (ε/2) (half_pos hε)
  have ht : Tendsto (fun n => (bump n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with n hn
  intro x
  rw [dist_comm]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  apply ContDiffBump.dist_normed_convolution_le (φ:=bump n) (μ:=volume)
    hf.continuous.aestronglyMeasurable
  exact fun y hy => (hd ((mem_ball.mp hy).trans hn)).le

theorem CircularConvex.smooth (h : CircularConvex f) (hf : Continuous f) (n : ℕ) :
    CircularConvex (Plane.smooth n f) := by
  intro θ t ht
  rw [smooth_iff,smooth_iff,smooth_iff,← integral_const_mul,
    ← integral_add (smooth_integrable n hf _) (smooth_integrable n hf _)]
  refine integral_mono ((smooth_integrable n hf θ).const_mul _)
    ((smooth_integrable n hf _).add (smooth_integrable n hf _)) (fun u => ?_)
  change 2*cos t*((bump n).normed volume u*f (θ-u)) ≤
    (bump n).normed volume u * f (θ-t-u) + (bump n).normed volume u * f (θ+t-u)
  rw [show θ-t-u = θ-u-t by ring,show θ+t-u = θ-u+t by ring,← mul_add,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h _ _ ht) ((bump n).nonneg_normed u)

end Plane

end Paper
end
