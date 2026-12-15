module

public import Paper.AtomicComparison
public import Paper.Raise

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

open ConvexVol.Radial Metric SupportSets CutFamily Sections
namespace Area
variable [Nontrivial X] {u x y z : X} {t s a b c r : ℝ}

open Equality
variable {φ : X → ℝ} {σ τ : Measure X}

/-! ## First variation with prescribed changes of all support heights -/

theorem integral_normal (hd : Window D) (hc : Continuous φ) :
    (∫ u, φ u ∂marginal D) = surface volume D (fun u _ => φ u) := by
  rw [marginal,Measure.fst,integral_map measurable_fst.aemeasurable hc.aestronglyMeasurable]
  exact Area.integral hd (f:=fun u _ => φ u) (hc.measurable.comp measurable_fst)

theorem first (hd : Window D) (hc : Continuous φ) :
    HasDerivWithinAt (fun t => volume.real (raised hd hc t)) (∫ u, φ u ∂marginal D)
      (Ici 0) 0 := by
  have hh := (Test.direction (-φ) hc.neg).volume_deriv volume hd
  rw [show surface volume D (Test.direction (-φ) hc.neg).val = ∫ u, (-φ) u ∂marginal D from
    (integral_normal hd hc.neg).symm] at hh
  simpa only [raised,Pi.neg_apply,integral_neg,neg_neg] using hh

omit [MeasurableSpace X] [BorelSpace X] in
theorem move_height (hd : Window D) (x : X) (t : ℝ) :
    raised hd (show Continuous (fun u => ⟪u,x⟫) from continuous_id.inner continuous_const) t =
      t • x +ᵥ D := by
  ext y
  rw [raised,Test.cut_iff,mem_vadd_set_iff_neg_vadd_mem,Frame.all_heights hd]
  apply forall_congr'
  intro u
  simp only [vadd_eq_add,inner_add_right,inner_neg_right,real_inner_smul_right,Test.direction,
    Pi.neg_apply,mul_neg]
  rw [add_comm ⟪u,y⟫]

theorem moment_zero (hd : Window D) (x : X) : (∫ u, ⟪u,x⟫ ∂marginal D) = 0 := by
  have hh := first hd (show Continuous (fun u => ⟪u,x⟫) from continuous_id.inner continuous_const)
  simp_rw [move_height hd x,vol_translate] at hh
  exact same_deriv hh (hasDerivWithinAt_const _ _ _)

end Area

end Paper
end
