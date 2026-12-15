module

public import Paper.Foundation
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Normed.Module.Alternating.Curry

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

/-! ## Smooth differential forms in a real vector space -/

abbrev Form (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (p : ℕ) :=
  X [⋀^Fin p]→L[ℝ] ℝ

instance form_finite [FiniteDimensional ℝ X] : FiniteDimensional ℝ (Form X p) := by
  induction p with
  | zero => exact (constOfIsEmptyLIE ℝ X ℝ (Fin 0)).toLinearEquiv.finiteDimensional
  | succ p ih =>
    let e : Form X (p+1) →ₗᵢ[ℝ] X →L[ℝ] Form X p := curryLeftLI
    let L : Form X (p+1) →ₗ[ℝ] (X →L[ℝ] Form X p) := e.toLinearMap
    have h : Function.Injective L := e.injective
    have hF : FiniteDimensional ℝ (X →L[ℝ] Form X p) := by infer_instance
    exact FiniteDimensional.of_injective (V₂ := X →L[ℝ] Form X p) L h

def smoothSpace (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (p : ℕ) :
    Submodule ℝ (X → Form X p) where
  carrier := {f | ContDiff ℝ ∞ f}
  zero_mem' := show ContDiff ℝ ∞ (fun _ : X => (0 : Form X p)) from contDiff_const
  add_mem' := by
    intro f g hf hg
    exact (show ContDiff ℝ ∞ f from hf).add (show ContDiff ℝ ∞ g from hg)
  smul_mem' := by
    intro a f hf
    exact (contDiff_const (c:=a)).smul (show ContDiff ℝ ∞ f from hf)

abbrev Smooth (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (p : ℕ) :=
  ↥(smoothSpace X p)

theorem smooth (f : Smooth X p) : ContDiff ℝ ∞ f.val := f.property

theorem diff (f : Smooth X p) (x : X) : DifferentiableAt ℝ f.val x :=
  (smooth f).differentiable (by simp) x

def atPoint (x : X) : Smooth X p →ₗ[ℝ] Form X p :=
  (LinearMap.proj x).comp (smoothSpace X p).subtype

theorem at_apply (f : Smooth X p) (x : X) : atPoint x f = f.val x := rfl

def const (c : Form X p) : Smooth X p := ⟨fun _ => c,show ContDiff ℝ ∞ (fun _ : X => c) from contDiff_const⟩

def one (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Smooth X 0 :=
  const (constOfIsEmptyLIE ℝ X ℝ (Fin 0) 1)

def mul (h : X → ℝ) (hh : ContDiff ℝ ∞ h) : Smooth X p →ₗ[ℝ] Smooth X p where
  toFun f := ⟨fun x => h x • f.val x,hh.smul (smooth f)⟩
  map_add' f g := Subtype.ext (funext fun x => smul_add (h x) (f.val x) (g.val x))
  map_smul' c f := Subtype.ext (funext fun x => smul_comm (h x) c (f.val x))

def exterior : Smooth X p →ₗ[ℝ] Smooth X (p+1) where
  toFun f := ⟨extDeriv f.val,by
    change ContDiff ℝ ∞ ((alternatizeUncurryFinCLM ℝ X ℝ (n:=p)) ∘ (fderiv ℝ f.val))
    exact ContinuousLinearMap.contDiff _ |>.comp ((smooth f).fderiv_right (m:=∞) (by simp))⟩
  map_add' f g := Subtype.ext (funext fun x => extDeriv_add (diff f x) (diff g x))
  map_smul' c f := Subtype.ext (funext fun x => extDeriv_smul c f.val)

theorem exterior_apply (f : Smooth X p) (x : X) : (exterior f).val x = extDeriv f.val x := rfl

theorem twice (f : Smooth X p) : exterior (exterior f) = 0 :=
  Subtype.ext (extDeriv_extDeriv (smooth f) (by simp))

theorem exterior_const (c : Form X p) : exterior (const c) = 0 := by
  apply Subtype.ext
  funext x
  change alternatizeUncurryFinCLM ℝ X ℝ (fderiv ℝ (fun _ : X => c) x) = 0
  rw [fderiv_const_apply,_root_.map_zero]

def ClosedOn (f : Smooth X p) (S : Set X) := ∀ x ∈ S, (exterior f).val x = 0

end DeRham
end Paper
end
