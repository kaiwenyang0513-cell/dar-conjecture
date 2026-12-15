module

public import Paper.GaugeInverse
public import Paper.StereographicForms

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

open ConvexVol.Radial Metric SupportSets CutFamily
open scoped ContDiff
open Sections Sections.SmoothBody Matrix Module
open scoped Matrix.Norms.Operator MatrixOrder

/-! ## A chart on the normal sphere omitting one pole -/

structure NormalChart (X Y I : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [LinearOrder I] [Fintype I] where
  e : OrthonormalBasis I ℝ X
  b : OrthonormalBasis (Option I) ℝ Y
  pole : Y
  pole_unit : ‖pole‖ = 1
  u : X → Y
  unit : ∀ x, ‖u x‖ = 1
  avoid : ∀ x, u x ≠ pole
  smooth : ContDiff ℝ ∞ u
  proj : Y → X
  inverse : ∀ x, proj (u x) = x
  inverse_unit : ∀ y : Y, ‖y‖ = 1 → y ≠ pole → u (proj y) = y
  proj_smooth : ∀ y : Y, ‖y‖ = 1 → y ≠ pole → ContDiffAt ℝ ∞ proj y

namespace NormalChart
variable {X Y I : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [LinearOrder I] [Fintype I]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] {K L D : Set Y} {i j : I} {x v : X}
    {s t r : ℝ} {z : ℝ × X} {u w : Y}

variable (N : NormalChart X Y I)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem ne_zero (x : X) : N.u x ≠ 0 := norm_ne_zero_iff.mp ((N.unit x).trans_ne one_ne_zero)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem immersive (x : X) : Function.Injective (fderiv ℝ N.u x) := by
  have hh := N.proj_smooth _ (N.unit x) (N.avoid x)
  have ht := fderiv_comp x (hh.differentiableAt (by simp)) (N.smooth.differentiable (by simp) x)
  rw [show N.proj ∘ N.u = id from funext N.inverse,fderiv_id] at ht
  exact Function.LeftInverse.injective (g:=fderiv ℝ N.proj (N.u x)) fun v =>
    (congrArg (fun C : X →L[ℝ] X => C v) ht).symm

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem tangent (x v : X) : ⟪N.u x,fderiv ℝ N.u x v⟫ = 0 := by
  have hd := (norm_derivative (N.ne_zero x)).comp x
    (N.smooth.differentiable (by simp) x).hasFDerivAt
  have hh : (fun y : Y => ‖y‖) ∘ N.u = fun _ => 1 := funext N.unit
  rw [hh,N.unit,inv_one,one_smul] at hd
  exact congrArg (fun C : X →L[ℝ] ℝ => C v) (hd.unique (hasFDerivAt_const 1 x))

structure Pair (K L : Set Y) : Prop where
  left : SmoothBody K
  right : SmoothBody L
  first : Window K
  second : Window L
  separated : Transverse K L

def point (K L : Set Y) (t : ℝ) (u : Y) :=
  (1-t) • contact K u + t • contact L u

def speed (K L : Set Y) (u : Y) := contact L u - contact K u

def scaled (K L : Set Y) (x : X) := (gap K L (N.u x))⁻¹ • N.u x

def position (K L : Set Y) (z : ℝ × X) := point K L z.1 (N.u z.2)

def chart (K L : Set Y) : Bochner.Surface X Y I where
  e := N.e.toBasis
  b := N.b
  y := N.scaled K L
  q := N.position K L
  f := rate L

end NormalChart
end Paper
end
