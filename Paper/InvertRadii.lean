module

public import Paper.DualSlope
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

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

namespace Sections
open ConvexVol.Radial Metric SupportSets CutFamily
variable {P Q R : Set X} {s γ ε η a b α β r : ℝ} {N : ℕ} [NeZero N] {U : Rotation X N}
    {u x y z : X}

open WithLp Module
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {b₀ c₀ z₀ : Y} {v : X} {t : ℝ}

namespace Upper
variable (H : Upper X Y)
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

open SmoothBody
open scoped ContDiff NNReal

/-! ## Invertibility of the Hessian in slope coordinates

The inverse map is locally Lipschitz by the ball summand estimate.
Passing its lower bound to the derivative rules out a kernel. -/

omit [FiniteDimensional ℝ Y] in
theorem radii_deriv (hd : SmoothBody D) (w : Y) :
    HasFDerivAt (H.inverseSlope D) (H.radii D w) w :=
  ((H.inverse_smooth hd).differentiable (by simp) w).hasFDerivAt

theorem radii_injective (hd : SmoothBody D) (w : Y) :
    Function.Injective (H.radii D w) := by
  obtain ⟨C,S,hS,hl⟩ := H.local_lipschitz hd.toRounded (H.inverse_mem hd w).1
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have ht := ((H.radii_deriv hd w).hasLineDerivAt v).tendsto_slope_zero_right
  have hh : ‖v‖ ≤ (C:ℝ) * ‖H.radii D w v‖ := by
    apply ge_of_tendsto (ht.norm.const_mul (C:ℝ))
    have hc : Tendsto (fun t : ℝ => w+t • v) (𝓝[>] 0) (𝓝 w) := by
      simpa using (show Continuous (fun t : ℝ => w+t • v) by fun_prop).continuousWithinAt
        (s:=Ioi (0:ℝ)) (x:=0) |>.tendsto
    filter_upwards [((H.radii_deriv hd w).continuousAt.tendsto.comp hc).eventually hS,
      self_mem_nhdsWithin] with t hy hp
    have hb := hl.dist_le_mul _ hy _ (mem_of_mem_nhds hS)
    change 0 < t at hp
    change dist (H.grad D (H.inverseSlope D (w+t • v))) _ ≤
      (C:ℝ) * dist (H.inverseSlope D (w+t • v)) _ at hb
    rw [(H.inverse_mem hd _).2,(H.inverse_mem hd _).2,dist_eq_norm,add_sub_cancel_left,
      norm_smul,Real.norm_of_nonneg hp.le,dist_eq_norm] at hb
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hp,mul_left_comm,← div_eq_inv_mul,
      le_div_iff₀ hp,mul_comm ‖v‖]
    exact hb
  rw [hv,norm_zero,mul_zero] at hh
  exact norm_le_zero_iff.mp hh

theorem grad_deriv (hd : SmoothBody D) (w : Y) :
    ∃ T : Y ≃L[ℝ] Y, (T : Y →L[ℝ] Y) = H.radii D w ∧
      HasFDerivAt (H.grad D) (T.symm : Y →L[ℝ] Y) (H.inverseSlope D w) := by
  have hi := H.radii_injective hd w
  let T := (LinearEquiv.ofBijective (H.radii D w).toLinearMap
    ⟨hi,(LinearMap.injective_iff_surjective (f:=(H.radii D w).toLinearMap)).mp hi⟩).toContinuousLinearEquiv
  have hn : H.base D ∈ 𝓝 (H.inverseSlope D w) :=
    isOpen_interior.mem_nhds (H.inverse_mem hd w).1
  refine ⟨T,rfl,HasFDerivAt.of_local_left_inverse
    ((H.grad_continuous hd.toRounded).continuousAt hn) (f:=H.inverseSlope D) ?_ ?_⟩
  · rw [(H.inverse_mem hd w).2]
    exact H.radii_deriv hd w
  · filter_upwards [hn] with y hy using H.inverse_grad hd hy

end Upper

end Sections
end Paper
end
