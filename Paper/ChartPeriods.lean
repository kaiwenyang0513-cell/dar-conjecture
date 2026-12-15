module

public import Paper.PathContinuity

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

/-! ## Periods under passage between radial and normal charts -/

omit h in
def maps (h : R.Journey N K L t) (s : Icc 0 t) : Coordinates R N K L s.val :=
  Classical.choice (h.restrict s.property).coordinates

omit h in
def start (h : R.Journey N K L t) : Icc 0 t := ⟨0,left_mem_Icc.mpr h.time.1⟩

omit h in
def finish (h : R.Journey N K L t) : Icc 0 t := ⟨t,right_mem_Icc.mpr h.time.1⟩

omit [FiniteDimensional ℝ X] in
theorem transfer_path (s : Icc 0 t) (hx : x ∈ R.contactDomain (blend K L t) L) :
    ContinuousAt (fun z : Icc 0 t × X => R.transfer N (blend K L z.1.val) z.2) (s,x) := by
  have hi : R.ray (blend K L s.val) x ∈ interior L := h.in_radial s.property hx
  have H := (h.restrict s.property).charts
  exact (N.proj_smooth _ (R.normal_unit H.window _) (H.avoid (interior_subset hi))
    ).continuousAt.comp (f:=fun z : Icc 0 t × X => R.normal (blend K L z.1.val) z.2)
      (h.normal_path s x)

omit [FiniteDimensional ℝ X] in
theorem retreat_path (s : Icc 0 t) (hx : x ∈ N.domain K L 0) :
    ContinuousAt (fun z : Icc 0 t × X => R.retreat N K L z.1.val z.2) (s,x) := by
  have H := h.restrict s.property
  have hi : x ∈ N.domain K L s.val := H.in_normal H.start.property hx
  have he := H.closed_avoid (H.support_boundary _) (H.closed_normal (subset_closure hi))
  have hc : Continuous (fun z : Icc 0 t × X => N.support K L z.1.val z.2) :=
    (h.pair.position_smooth N).continuous.comp (continuous_fst.subtype_val.prodMk continuous_snd)
  exact (R.angle_smooth (H.support_ne _) he).continuousAt.comp (f:=fun z : Icc 0 t × X =>
    N.support K L z.1.val z.2) hc.continuousAt

theorem radial_period (hP : P.Cycle) (hS : IsCompact S) (hb : P.BoundedOn S)
    (hi : S ⊆ R.contactDomain (blend K L t) L) (ha : ClosedOn α (N.domain K L t))
    (s r : Icc 0 t) :
    P (pull (h.maps s).out (h.maps s).forward α) =
      P (pull (h.maps r).out (h.maps r).forward α) := by
  have he := hP.path hb hS (h.pair.domain_open N t) ha
    (fun u : Icc 0 t => (h.maps u).out) (fun u => R.transfer N (blend K L u.val))
    (fun u => (h.maps u).forward)
    (fun u _ hx => (h.maps u).out_eq (h.in_radial u.property (hi hx)))
    (fun u _ hx => h.transfer_path u (hi hx)) (fun u _ hx => h.in_normal u.property
      ((h.restrict u.property).charts.maps (h.in_radial u.property (hi hx))))
  have : PreconnectedSpace (Icc (0:ℝ) t) := Subtype.preconnectedSpace isPreconnected_Icc
  exact he.apply_eq_of_preconnectedSpace s r

theorem normal_period (hP : P.Cycle) (hS : IsCompact S) (hb : P.BoundedOn S)
    (hi : S ⊆ N.domain K L 0)
    (ha : ClosedOn α (R.contactDomain (blend K L 0) L)) (s r : Icc 0 t) :
    P (pull (h.maps s).back (h.maps s).backward α) =
      P (pull (h.maps r).back (h.maps r).backward α) := by
  have he := hP.path hb hS (R.contact_open (h.restrict h.start.property).charts.window L) ha
    (fun u : Icc 0 t => (h.maps u).back) (fun u => R.retreat N K L u.val)
    (fun u => (h.maps u).backward)
    (fun u _ hx => (h.maps u).back_eq ((h.restrict u.property).in_normal
      (left_mem_Icc.mpr u.property.1) (hi hx)))
    (fun u _ hx => h.retreat_path u (hi hx)) (fun u _ hx =>
      (h.restrict u.property).in_radial (left_mem_Icc.mpr u.property.1)
      (((h.restrict u.property).retreat_maps
        ((h.restrict u.property).in_normal (left_mem_Icc.mpr u.property.1) (hi hx))).1))
  have : PreconnectedSpace (Icc (0:ℝ) t) := Subtype.preconnectedSpace isPreconnected_Icc
  exact he.apply_eq_of_preconnectedSpace s r

end Journey

end NormalChart
end Paper
end
