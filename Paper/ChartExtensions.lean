module

public import Paper.ClosedContacts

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
namespace NormalChart
variable {X Y I : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [LinearOrder I] [Fintype I]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] {K L D : Set Y} {i j : I} {x v : X}
    {s t r : ℝ} {z : ℝ × X} {u w : Y}
variable {N : NormalChart X Y I}

open WithLp
variable {R : NormalChart X Y I} {a b c : ℝ} {p : ℕ} {A U : Set X} {y : Y}

variable (R : NormalChart X Y I)

variable [Nontrivial Y]

open Equality
variable (N : NormalChart X Y I)

open DeRham
variable {R N} {S : Set X} {P : Current X p} {α β : Smooth X p}

namespace Journey
variable (h : R.Journey N K L t)
include h

/-! ## Smooth extensions of the two changes of variables -/

theorem extend_transfer :
    ∃ f : X → X, ContDiff ℝ ∞ f ∧ ∀ x ∈ closure (R.contactDomain (blend K L t) L),
      f =ᶠ[𝓝 x] R.transfer N (blend K L t) := by
  let D := blend K L t
  let U := {x | R.normal D x ≠ N.pole}
  have ho : IsOpen U := isOpen_ne_fun (R.normal_smooth h.charts.window h.charts.smooth).continuous
    continuous_const
  refine extension h.radial_compact ho (fun _ hx => h.charts.avoid (h.closed_radial hx)) ?_
  intro x hx
  exact (N.proj_smooth _ (R.normal_unit h.charts.window x) hx).comp x
    (R.normal_smooth h.charts.window h.charts.smooth).contDiffAt

theorem extend_retreat :
    ∃ g : X → X, ContDiff ℝ ∞ g ∧ ∀ x ∈ closure (N.domain K L t),
      g =ᶠ[𝓝 x] R.retreat N K L t := by
  let V := N.support K L t
  have hv := h.pair.support_smooth N t
  have hs : ContDiff ℝ ∞ (fun z => ‖V z‖⁻¹ • V z) :=
    ((hv.norm ℝ h.support_ne).inv fun z => norm_ne_zero_iff.mpr (h.support_ne z)).smul hv
  let U := {z | ‖V z‖⁻¹ • V z ≠ R.pole}
  have ho : IsOpen U := isOpen_ne_fun hs.continuous continuous_const
  refine extension h.normal_compact ho (fun x hx => h.closed_avoid (h.support_boundary x)
    (h.closed_normal hx)) ?_
  exact fun x hx => (R.angle_smooth (h.support_ne x) hx).comp x hv.contDiffAt

omit h in
structure Coordinates (R N : NormalChart X Y I) (K L : Set Y) (t : ℝ) where
  inside : R.Journey N K L t
  out : X → X
  back : X → X
  forward : ContDiff ℝ ∞ out
  backward : ContDiff ℝ ∞ back
  toNormal : ∀ x ∈ closure (R.contactDomain (blend K L t) L),
    out =ᶠ[𝓝 x] R.transfer N (blend K L t)
  toRadial : ∀ x ∈ closure (N.domain K L t), back =ᶠ[𝓝 x] R.retreat N K L t

theorem coordinates : Nonempty (Coordinates R N K L t) := by
  obtain ⟨f,hf,he⟩ := h.extend_transfer
  obtain ⟨g,hg,hh⟩ := h.extend_retreat
  exact ⟨h,f,g,hf,hg,he,hh⟩

omit h
namespace Coordinates
variable (C : Coordinates R N K L t)
omit [FiniteDimensional ℝ X]

theorem out_eq (hx : x ∈ R.contactDomain (blend K L t) L) :
    C.out x = R.transfer N (blend K L t) x :=
  (C.toNormal x (subset_closure hx)).self_of_nhds

theorem back_eq (hx : x ∈ N.domain K L t) :
    C.back x = R.retreat N K L t x :=
  (C.toRadial x (subset_closure hx)).self_of_nhds

theorem forward_maps : MapsTo C.out (R.contactDomain (blend K L t) L) (N.domain K L t) :=
  fun _ hx => (C.out_eq hx).symm ▸ C.inside.charts.maps hx

theorem backward_maps : MapsTo C.back (N.domain K L t) (R.contactDomain (blend K L t) L) :=
  fun _ hx => (C.back_eq hx).symm ▸ (C.inside.retreat_maps hx).1

theorem inverse (hx : x ∈ R.contactDomain (blend K L t) L) : C.back (C.out x) = x := by
  rw [C.back_eq (C.forward_maps hx),C.out_eq hx]
  exact C.inside.charts.inverse hx

theorem right (hx : x ∈ N.domain K L t) : C.out (C.back x) = x := by
  rw [C.out_eq (C.backward_maps hx),C.back_eq hx]
  exact (C.inside.retreat_maps hx).2

end Coordinates

end Journey

end NormalChart
end Paper
end
