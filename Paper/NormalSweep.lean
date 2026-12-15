module

public import Paper.SweepIntegration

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

variable (N : NormalChart X Y I)

variable [Nontrivial Y]

open Equality Compound Sweep
variable {T M : ℝ}

/-! ## Smooth normal coordinates for each approximating sweep -/

def normalSlab (K L : Set Y) (T : ℝ) :=
  {z : ℝ × X | z.1 ∈ Ioo (0:ℝ) T ∧ z.2 ∈ N.domain K L z.1}

def label (K L : Set Y) (y : Y) := N.proj (Sweep.outward K L y)

def tagged (K L : Set Y) (y : Y) := (time K L y,N.label K L y)

structure Front (K L : Set Y) (T : ℝ) : Prop where
  pair : Pair K L
  pole : gap K L N.pole ≤ 0
  duration : T ∈ Ioo (0:ℝ) 1

namespace Front
variable {N} (h : N.Front K L T)
include h
omit [FiniteDimensional ℝ X]

omit [Nontrivial Y] [FiniteDimensional ℝ Y] in
theorem tube : Tube K L T :=
  ⟨h.pair.first,h.pair.second,h.pair.separated,h.pair.left.padded,h.duration⟩

omit [Nontrivial Y] in
theorem interval (hz : z ∈ N.normalSlab K L T) : z.1 ∈ Ioo (0:ℝ) 1 :=
  ⟨hz.1.1,hz.1.2.trans h.duration.2⟩

omit [Nontrivial Y] in
theorem opened : IsOpen (N.normalSlab K L T) :=
  (isOpen_Ioo.preimage continuous_fst).inter (isOpen_lt continuous_const (h.pair.depth_continuous N))

theorem gap_at (hz : z ∈ N.normalSlab K L T) : 0 < gap K L (N.u z.2) :=
  h.pair.gap_on (h.interval hz).2 hz.2

theorem hit (hz : z ∈ N.normalSlab K L T) : Hit K L (N.position K L z) z.1 := by
  have ht := h.interval hz
  exact ⟨Ioo_subset_Ico_self ht,Gauge.boundary (h.pair.smooth_blend ht).toSolid
    (h.pair.point_face (Ioo_subset_Icc_self ht) (N.unit z.2)) (N.ne_zero z.2),h.pair.at_inside hz.2⟩

theorem into : MapsTo (N.position K L) (N.normalSlab K L T) (Sweep.region K L T) :=
  fun _ hz => h.tube.region_of_hit (h.hit hz) hz.1

theorem normal (hz : z ∈ N.normalSlab K L T) :
    Sweep.outward K L (N.position K L z) = N.u z.2 := by
  rw [Sweep.outward,h.tube.time_eq (h.hit hz)]
  obtain ⟨a,ha⟩ := h.tube.ball (h.hit hz).1
  exact normal_at (h.tube.window (h.hit hz).1) ha (N.unit z.2)
    (h.pair.point_face (Ioo_subset_Icc_self (h.interval hz)) (N.unit _))

theorem inverse (hz : z ∈ N.normalSlab K L T) : N.tagged K L (N.position K L z) = z := by
  rw [tagged,label,h.tube.time_eq (h.hit hz),h.normal hz,N.inverse]

theorem injective : InjOn (N.position K L) (N.normalSlab K L T) :=
  LeftInvOn.injOn (f₁':=N.tagged K L) fun _ hz => h.inverse hz

theorem decode (hy : y ∈ Sweep.region K L T) :
    N.u (N.label K L y) = Sweep.outward K L y :=
  N.inverse_unit _ (h.tube.unit hy) (fun he =>
    (h.tube.gap_pos hy).not_ge (he.symm ▸ h.pole))

theorem recovers (hy : y ∈ Sweep.region K L T) : N.position K L (N.tagged K L y) = y := by
  have ht := h.tube.occurs hy
  have hs := h.pair.smooth_blend (show time K L y ∈ Ioo (0:ℝ) 1 from ⟨ht.1.1,ht.2.1.2⟩)
  have hu := norm_ne_zero_iff.mp ((h.tube.unit hy).trans_ne one_ne_zero)
  change point K L (time K L y) (N.u (N.label K L y)) = y
  rw [h.decode hy]
  exact (hs.contact_eq hu (h.pair.point_face (Ico_subset_Icc_self ht.2.1) (h.tube.unit hy))).symm.trans
    (hs.contact_eq hu (h.tube.face_at hy))

theorem records (hy : y ∈ Sweep.region K L T) : N.tagged K L y ∈ N.normalSlab K L T := by
  refine ⟨(h.tube.occurs hy).1,?_⟩
  change 0 < 1-rate L (N.position K L (N.tagged K L y))
  rw [h.recovers hy,sub_pos]
  exact (Gauge.inside h.pair.second).mp hy.1.1

theorem onto : N.position K L '' N.normalSlab K L T = Sweep.region K L T :=
  Subset.antisymm h.into.image_subset fun _ hy => ⟨_,h.records hy,h.recovers hy⟩

end Front

end NormalChart
end Paper
end
