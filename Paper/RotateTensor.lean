module

public import Paper.DirectionMeasure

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

/-! ## Rotating successive derivatives by the chain rule -/

structure Twist (X E : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] where
  op : GroupOf X → E →L[ℝ] E
  cont : Continuous op
  one : ∀ z, op 1 z = z
  bound : ∀ g z, ‖op g z‖ ≤ ‖z‖

namespace Twist
open ContinuousLinearMap
variable (T : Twist X E)

def scalar (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] : Twist X ℝ :=
  ⟨fun _ => .id ℝ ℝ,continuous_const,fun _ => rfl,fun _ _ => le_rfl⟩

def step : Twist X (X →L[ℝ] E) where
  op g := ((act g⁻¹).precomp E).comp ((T.op g).postcomp X)
  cont := by
    have h₁ : Continuous (fun g : GroupOf X => (act g⁻¹).precomp E :
        GroupOf X → (X →L[ℝ] E) →L[ℝ] (X →L[ℝ] E)) :=
      ((compL ℝ X X E).flip.continuous.comp (act_cont.comp continuous_inv))
    have h₂ : Continuous (fun g => (T.op g).postcomp X :
        GroupOf X → (X →L[ℝ] E) →L[ℝ] (X →L[ℝ] E)) :=
      (compL ℝ X E E).continuous.comp T.cont
    exact h₁.clm_comp h₂
  one := by
    intro L
    ext x
    change T.op 1 (L (act 1⁻¹ x)) = L x
    rw [T.one,inv_one,act_one]
  bound := by
    intro g L
    apply opNorm_le_bound _ (norm_nonneg _)
    intro x
    exact (T.bound _ _).trans ((L.le_opNorm (act g⁻¹ x)).trans_eq (by rw [act_norm]))

def spin (F : X → E) (x : X) (g : GroupOf X) := T.op g (F (act g⁻¹ x))

theorem spin_bound (F G : X → E) (x : X) (g : GroupOf X) :
    ‖T.spin F x g - T.spin G x g‖ ≤ ‖F (act g⁻¹ x) - G (act g⁻¹ x)‖ := by
  unfold spin
  rw [← map_sub]
  exact T.bound _ _

theorem spin_deriv (hd : DifferentiableAt ℝ F (act g⁻¹ x)) :
    HasFDerivAt (fun y => T.spin F y g) (T.step.spin (fderiv ℝ F) x g) x :=
  (T.op g).hasFDerivAt.comp x (hd.hasFDerivAt.comp x (act g⁻¹).hasFDerivAt)

theorem spin_cont (hc : ∀ u ≠ (0:X), ContinuousAt F u) (hx : x ≠ 0) :
    Continuous (T.spin F x) := by
  refine T.cont.clm_apply (continuous_iff_continuousAt.mpr fun g => ?_)
  exact (hc _ (norm_ne_zero_iff.mp ((act_norm _ _).trans_ne
    (norm_ne_zero_iff.mpr hx)))).comp (f:=fun g : GroupOf X => act g⁻¹ x)
      ((act_cont.comp continuous_inv).clm_apply continuous_const).continuousAt

end Twist
end RegularGauge
end Sections
end Paper
end
