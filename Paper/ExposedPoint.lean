module

public import Paper.Faces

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

/-! ## Smooth support and a continuous selection on the unit sphere -/

namespace Face

open scoped ContDiff
omit [MeasurableSpace X] [BorelSpace X]
variable {x u : X}

/-- Extension to the entire space, vanishing at zero. -/
def point (D : Set X) (u : X) :=
  ‖u‖ • (InnerProductSpace.toDual ℝ X).symm (fderiv ℝ (ht D) u)

omit [FiniteDimensional ℝ X] in
theorem gradient (hd : Solid D) (hf : DifferentiableAt ℝ (ht D) u) (hx : x ∈ face D u) :
    fderiv ℝ (ht D) u = innerSL ℝ x := by
  have h : IsLocalMin (ht D - ⇑(innerSL ℝ x)) u := by
    refine Eventually.of_forall (fun v => ?_)
    simp only [Pi.sub_apply,innerSL_apply_apply,real_inner_comm _ x,hx.2,sub_self]
    exact sub_nonneg.mpr (hd.le v hx.1)
  exact sub_eq_zero.mp (h.hasFDerivAt_eq_zero (hf.hasFDerivAt.sub (innerSL ℝ x).hasFDerivAt))

theorem point_eq (hd : Solid D) (hf : DifferentiableAt ℝ (ht D) u)
    (hx : x ∈ face D u) : point D u = ‖u‖ • x := by
  rw [point,gradient hd hf hx]
  exact congrArg (‖u‖ • ·) ((InnerProductSpace.toDual ℝ X).symm_apply_apply x)

theorem point_cont (hd : Solid D) (hf : ∀ w : X, w ≠ 0 → ContDiffAt ℝ ∞ (ht D) w) :
    Continuous (point D) := by
  refine continuous_iff_continuousAt.mpr fun w => ?_
  by_cases hw : w = 0
  · subst w
    obtain ⟨B,hB⟩ := hd.compact.exists_bound_of_continuousOn (continuous_id (X:=X)).continuousOn
    rw [ContinuousAt,show point D 0 = 0 by simp [point],tendsto_zero_iff_norm_tendsto_zero]
    have h := (continuousAt_id (x:=(0:X))).tendsto.norm.mul_const B
    simp only [id_eq,norm_zero,zero_mul] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => norm_nonneg _) (fun v => ?_)
    by_cases hv : v = 0
    · simp [hv,point]
    obtain ⟨x,hx,he⟩ := hd.attains v
    rw [point_eq hd ((hf v hv).differentiableAt (by simp)) ⟨hx,he⟩,norm_smul,norm_norm]
    exact mul_le_mul_of_nonneg_left (hB x hx) (norm_nonneg _)
  exact continuousAt_id.norm.smul ((InnerProductSpace.toDual ℝ X).symm.continuous.continuousAt.comp
    ((hf w hw).continuousAt_fderiv (by simp)))

end Face

end Paper
end
