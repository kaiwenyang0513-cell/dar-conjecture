module

public import Paper.SineKernel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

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

/-! ## The angular second difference before smoothing -/

open Real

structure Pair (x y : X) : Prop where
  first : ‖x‖ = 1
  second : ‖y‖ = 1
  orth : ⟪x,y⟫ = 0

def circle (x y : X) (θ : ℝ) := cos θ • x + sin θ • y
def tangent (x y : X) (θ : ℝ) := (-sin θ) • x + cos θ • y

def CircularConvex (f : ℝ → ℝ) : Prop :=
  ∀ θ : ℝ, ∀ t ∈ Ioo (0:ℝ) (π/2), (2*cos t)*f θ ≤ f (θ-t) + f (θ+t)

variable {x y : X} {p : ℝ}

section algebra
omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]

theorem Pair.unit (h : Pair x y) (a b : ℝ) (he : a^2 + b^2 = 1) :
    ‖a • x + b • y‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,h.orth,norm_smul,
    norm_smul,h.first,h.second,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  linarith

theorem Pair.circle_unit (h : Pair x y) (θ : ℝ) : ‖circle x y θ‖ = 1 :=
  h.unit _ _ (cos_sq_add_sin_sq θ)

theorem Pair.tangent_unit (h : Pair x y) (θ : ℝ) : ‖tangent x y θ‖ = 1 :=
  h.unit _ _ (by rw [neg_sq,sin_sq_add_cos_sq])

theorem Pair.angle (h : Pair x y) (a b : ℝ) : ⟪circle x y a,tangent x y b⟫ = sin (a-b) := by
  have hyx := (real_inner_comm x y).trans h.orth
  simp only [circle,tangent,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,h.orth,hyx,real_inner_self_eq_norm_sq,h.first,h.second,sin_sub]
  ring

theorem Pair.corner (h : Pair x y) (θ : ℝ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) (π/2)) :
    Corner (circle x y (θ-t)) (circle x y (θ+t))
      (tangent x y (θ-t)) (-tangent x y (θ+t)) := by
  refine ⟨h.circle_unit _,h.circle_unit _,h.tangent_unit _,
    (norm_neg _).trans (h.tangent_unit _),?_,?_,?_,?_⟩
  · rw [h.angle,sub_self,sin_zero]
  · rw [inner_neg_right,h.angle,sub_self,sin_zero,neg_zero]
  · rw [inner_neg_right,h.angle,h.angle,← sin_neg,neg_sub]
  rw [h.angle,show θ+t-(θ-t) = 2*t by ring]
  exact sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])

theorem circle_sum (x y : X) (θ t : ℝ) :
    circle x y (θ-t) + circle x y (θ+t) = (2*cos t) • circle x y θ := by
  unfold circle
  rw [cos_sub,cos_add,sin_sub,sin_add]
  module

theorem uniform_circle (x y : X) : UniformContinuous (circle x y) := by
  let L (x : X) : ℝ →L[ℝ] X := ContinuousLinearMap.toSpanSingleton ℝ x
  exact ((L x).uniformContinuous.comp lipschitzWith_cos.uniformContinuous).add
    ((L y).uniformContinuous.comp lipschitzWith_sin.uniformContinuous)

end algebra

omit [MeasurableSpace X] [BorelSpace X] in
theorem Pair.uniform (h : Pair x y) {f : X → ℝ} (hf : Continuous f) :
    UniformContinuous (fun θ => f (circle x y θ)) := by
  have hh := (isCompact_sphere (0:X) 1).uniformContinuousOn_of_continuous hf.continuousOn
  have hi := hh.comp (uniform_circle x y).uniformContinuousOn (s:=univ)
    (fun z _ => mem_sphere_zero_iff_norm.mpr (h.circle_unit z))
  exact uniformContinuousOn_univ.mp hi

theorem angular [Nontrivial X] (hp : Pair x y) (hn : d = 2)
    (hk : Window K) (hd : Window D) (hc : Dominates K D p) :
    CircularConvex (fun θ => diff K D p (circle x y θ)) := by
  intro θ t ht
  have h := (hp.corner θ ht).comparison hn hk hd hc
  have hcos := cos_nonneg_of_mem_Icc (x:=t) ⟨by linarith [ht.1,pi_pos],ht.2.le⟩
  rw [circle_sum,diff_hom hk.toSolid hd.toSolid p (2*cos t) (by positivity)] at h
  exact h

end Plane

end Paper
end
