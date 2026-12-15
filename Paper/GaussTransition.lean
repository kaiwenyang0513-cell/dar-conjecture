module

public import Paper.RadialDomains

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

/-! ## Diffeomorphism of the two contact domains in the smooth case -/

def transfer (D : Set Y) (x : X) := N.proj (R.normal D x)

def support (K L : Set Y) (t : ℝ) (x : X) := R.position K L (t,x)

structure Cover (K L : Set Y) (t : ℝ) : Prop where
  pair : Pair K L
  time : t ∈ Ico 0 1
  radial : rate K R.pole ≤ rate L R.pole
  pole : gap K L N.pole ≤ 0

variable {R N}

namespace Cover
variable (h : R.Cover N K L t)
include h

omit [FiniteDimensional ℝ X]

omit [FiniteDimensional ℝ Y] [Nontrivial Y] in
theorem window : Window (blend K L t) :=
  blend_window h.pair.first h.pair.second (Ico_subset_Icc_self h.time)

omit [FiniteDimensional ℝ Y] [Nontrivial Y] in
theorem smooth : SmoothBody (blend K L t) := by
  rcases h.time.1.eq_or_lt with he|he
  · rw [← he,blend_zero _ h.pair.second.ne]; exact h.pair.left
  exact h.pair.smooth_blend ⟨he,h.time.2⟩

theorem point_eq (x : X) : point K L t (R.normal (blend K L t) x) =
    R.ray (blend K L t) x := by
  have hu := R.normal_unit h.window x
  have hn := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  exact (h.smooth.contact_eq hn (h.pair.point_face (Ico_subset_Icc_self h.time) hu)).symm.trans
    (h.smooth.contact_eq hn (R.ray_face h.window x))

theorem gap_pos (hx : R.ray (blend K L t) x ∈ L) :
    0 < gap K L (R.normal (blend K L t) x) :=
  h.pair.speed_positive (R.normal_unit h.window _) h.time.2 (by rw [h.point_eq]; exact hx)

theorem avoid (hx : R.ray (blend K L t) x ∈ L) :
    R.normal (blend K L t) x ≠ N.pole := fun he =>
  (h.gap_pos hx).not_ge (he.symm ▸ h.pole)

theorem unit (hx : R.ray (blend K L t) x ∈ L) :
    N.u (R.transfer N (blend K L t) x) = R.normal (blend K L t) x :=
  N.inverse_unit _ (R.normal_unit h.window _) (h.avoid hx)

theorem identity (hx : R.ray (blend K L t) x ∈ L) :
    N.support K L t (R.transfer N (blend K L t) x) = R.ray (blend K L t) x := by
  change point K L t (N.u (R.transfer N (blend K L t) x)) = _
  rw [h.unit hx,h.point_eq]

theorem smooth_at (hx : R.ray (blend K L t) x ∈ L) :
    ContDiffAt ℝ ∞ (R.transfer N (blend K L t)) x :=
  (N.proj_smooth _ (R.normal_unit h.window _) (h.avoid hx)).comp x
    (R.normal_smooth h.window h.smooth).contDiffAt

theorem maps (hx : x ∈ R.contactDomain (blend K L t) L) :
    R.transfer N (blend K L t) x ∈ N.domain K L t := by
  have hh : R.ray (blend K L t) x ∈ interior L := hx
  change 0 < 1 - rate L (N.support K L t (R.transfer N (blend K L t) x))
  rw [h.identity (interior_subset hh)]
  exact sub_pos.mpr ((Gauge.inside h.pair.second).mp hh)

theorem inverse (hx : x ∈ R.contactDomain (blend K L t) L) :
    R.angle (N.support K L t (R.transfer N (blend K L t) x)) = x := by
  rw [h.identity (interior_subset (show R.ray _ _ ∈ interior L from hx)),R.angle_ray h.window]

theorem bijection : BijOn (R.transfer N (blend K L t))
    (R.contactDomain (blend K L t) L) (N.domain K L t) := by
  refine ⟨fun _ hx => h.maps hx,?_,?_⟩
  · intro x hx y hy he
    rw [← h.inverse hx,he,h.inverse hy]
  intro y hy
  let q := N.support K L t y
  have hf : q ∈ face (blend K L t) (N.u y) :=
    h.pair.point_face (Ico_subset_Icc_self h.time) (N.unit y)
  have hb := Gauge.boundary h.window.toSolid hf (N.ne_zero y)
  have hn : q ≠ 0 := fun he => hb.2 (he.symm ▸ h.window.zero)
  have hi : q ∈ interior L := h.pair.at_inside hy
  have he := R.radial_avoid h.pair.first h.pair.second (Ico_subset_Icc_self h.time)
    h.radial hb hi
  have hh := (R.ray_angle h.window hn he).trans (Gauge.project_eq h.window hb)
  refine ⟨R.angle q,show R.ray _ _ ∈ interior L from hh.symm ▸ hi,?_⟩
  obtain ⟨a,ha⟩ := h.smooth.padded
  rw [transfer,R.normal_angle h.window ha hn he,Sections.normal_at h.window ha (N.unit y) hf,
    N.inverse]

end Cover

end NormalChart
end Paper
end
