module

public import Paper.CylinderDerivative

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace DeRham
open ContinuousAlternatingMap
open scoped ContDiff
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {p k : ℕ} {S U : Set X} {x y z : X}

/-! ## Integration along the cylinder parameter commutes with spatial differentiation -/

variable [FiniteDimensional ℝ X]

omit [FiniteDimensional ℝ X] in
theorem part_int (f : Smooth (X × ℝ) (p+1)) (x : X) :
    IntegrableOn (fun t => part f t x) (Icc 0 1) :=
  ((time_smooth f).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
    isCompact_Icc

def primitive : Smooth (X × ℝ) (p+1) →ₗ[ℝ] Smooth X p where
  toFun f := ⟨fun x => ∫ t in Icc (0:ℝ) 1, part f t x,
    integral_smooth (time_smooth f) isCompact_Icc volume⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    change (∫ t in Icc (0:ℝ) 1, time X p (f.val (x,t) + g.val (x,t))) =
      (∫ t in Icc (0:ℝ) 1, part f t x) + ∫ t in Icc (0:ℝ) 1, part g t x
    simp_rw [_root_.map_add]
    exact integral_add (part_int f x) (part_int g x)
  map_smul' a f := by
    apply Subtype.ext
    funext x
    change (∫ t in Icc (0:ℝ) 1, time X p (a • f.val (x,t))) =
      a • ∫ t in Icc (0:ℝ) 1, time X p (f.val (x,t))
    simp_rw [_root_.map_smul,integral_smul]

omit [FiniteDimensional ℝ X] in
theorem derivative_part (f : Smooth (X × ℝ) (p+1)) (x : X) (t : ℝ) :
    fderiv ℝ (part f t) x = firstD (fun z => time X p (f.val z)) (x,t) :=
  (firstD_has (time_smooth f) x t).fderiv

omit [FiniteDimensional ℝ X] in
theorem part_exterior_cont (f : Smooth (X × ℝ) (p+1)) (x : X) :
    Continuous (fun t => extDeriv (part f t) x) := by
  simp only [extDeriv,derivative_part]
  exact (alternatizeUncurryFinCLM ℝ X ℝ (n:=p)).continuous.comp
    ((firstD_smooth (time_smooth f)).continuous.comp (continuous_const.prodMk continuous_id))

theorem exterior_integral (f : Smooth (X × ℝ) (p+1)) (x : X) :
    (exterior (primitive f)).val x = ∫ t in Icc (0:ℝ) 1, extDeriv (part f t) x := by
  let g := fun z => time X p (f.val z)
  let F := fun t => firstD g (x,t)
  have hi : IntegrableOn F (Icc (0:ℝ) 1) :=
    ((firstD_smooth (time_smooth f)).continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact isCompact_Icc
  change alternatizeUncurryFinCLM ℝ X ℝ
    (fderiv ℝ (fun z => ∫ t in Icc (0:ℝ) 1, g (z,t)) x) = _
  rw [(integral_has (show ContDiff ℝ ∞ g from time_smooth f) isCompact_Icc volume x).fderiv,
    ← ContinuousLinearMap.integral_comp_comm _ hi]
  simp only [extDeriv,derivative_part]
  rfl

end DeRham
end Paper
end
