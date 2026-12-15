module

public import Paper.CarriedPeriods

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

open Bochner.Minimum
variable {Q : Periods X p}

namespace Journey
variable (h : R.Journey N K L t)
include h

/-! ## Every pulled-back slice has the original periods -/

omit h in
def tests (h : R.Journey N K L t) (Q : Periods X p) :=
  Carried.push Q (h.maps h.start).forward

theorem tests_inside (hq : Q.supported S) (hs : IsCompact S)
    (hi : S ⊆ R.contactDomain (blend K L t) L) :
    ∃ W, IsCompact W ∧ W ⊆ N.domain K L 0 ∧ (h.tests Q).supported W := by
  have hm := h.in_radial h.start.property
  exact ⟨_,hs.image (h.maps h.start).forward.continuous,
    image_subset_iff.mpr (fun _ hx => (h.maps h.start).forward_maps (hm (hi hx))),
    Carried.supported hq hs _⟩

theorem initial_lift (hq : Q.supported S)
    (hi : S ⊆ R.contactDomain (blend K L t) L)
    (ha : Q.represents (R.contactDomain (blend K L 0) L) α) :
    (h.tests Q).represents (N.domain K L 0)
      (pull (h.maps h.start).back (h.maps h.start).backward α) :=
  (h.maps h.start).push_represents hq (hi.trans (h.in_radial h.start.property)) ha

theorem final_lift (hq : Q.supported S) (hs : IsCompact S)
    (hi : S ⊆ R.contactDomain (blend K L t) L)
    (ha : Q.represents (R.contactDomain (blend K L 0) L) α) :
    (h.tests Q).represents (N.domain K L t)
      (pull (h.maps h.finish).back (h.maps h.finish).backward α) := by
  have h₀ := h.initial_lift hq hi ha
  obtain ⟨W,hW,hw,hc⟩ := h.tests_inside hq hs hi
  refine ⟨ha.1.pullback (h.maps h.finish).backward (fun _ hx =>
    h.in_radial h.start.property ((h.maps h.finish).backward_maps hx)),?_⟩
  intro z hz
  exact (h.normal_period ((h.tests Q).cycles z hz) hW (hc z hz) hw ha.1
    h.finish h.start).trans (h₀.2 _ hz)

theorem lifted_period (hq : Q.supported S) (hs : IsCompact S)
    (hi : S ⊆ R.contactDomain (blend K L t) L)
    (hb : (h.tests Q).represents (N.domain K L t) β) (s : Icc 0 t) :
    Q.represents (R.contactDomain (blend K L s.val) L)
      (pull (h.maps s).out (h.maps s).forward β) := by
  refine ⟨hb.1.pullback (h.maps s).forward
    (fun _ hx => h.in_normal s.property ((h.maps s).forward_maps hx)),?_⟩
  intro z hz
  have he := h.radial_period (Q.cycles z hz) hs (hq _ hz) hi hb.1 s h.start
  exact he.trans (hb.2 (Current.push _ (h.maps h.start).forward z.1,z.2) ⟨z,hz,rfl⟩)

theorem zero_lifts {α : Smooth X 0} (ha : ClosedOn α (R.contactDomain (blend K L 0) L))
    (hx : x ∈ N.domain K L 0) (s : Icc 0 t) :
    (pull (h.maps s).back (h.maps s).backward α).val x =
    (pull (h.maps h.start).back (h.maps h.start).backward α).val x := by
  have hf := (scalar_local (R.contact_open (h.restrict h.start.property).charts.window L) ha).2
  have he : IsLocallyConstant (fun u : Icc 0 t => readZero α (R.retreat N K L u.val x)) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro u
    have H := h.restrict u.property
    have hi := H.in_normal (left_mem_Icc.mpr u.property.1) hx
    have hi' := H.in_radial (left_mem_Icc.mpr u.property.1) (H.retreat_maps hi).1
    exact ((h.retreat_path u hx).comp (f:=fun v => (v,x)) (x:=u)
      (continuousAt_id.prodMk continuousAt_const)).eventually (hf _ hi')
  have : PreconnectedSpace (Icc (0:ℝ) t) := Subtype.preconnectedSpace isPreconnected_Icc
  have hh := he.apply_eq_of_preconnectedSpace s h.start
  rw [pull_apply,pull_apply,(h.maps s).back_eq
    ((h.restrict s.property).in_normal (left_mem_Icc.mpr s.property.1) hx),
    (h.maps h.start).back_eq hx]
  ext v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  exact (congrArg (α.val _) (Subsingleton.elim _ (0 : Fin 0 → X))).trans
    (hh.trans (congrArg (α.val _) (Subsingleton.elim (0 : Fin 0 → X) _)))

end Journey

end NormalChart
end Paper
end
