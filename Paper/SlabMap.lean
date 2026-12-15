module

public import Paper.SeparatedLabels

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

variable [Nontrivial Y] {A : Set ℝ} {U T : Set X}

open Equality
variable {a b c d q : ℝ} {F G : Y → ℝ} {y : Y}

/-! ## A change of variables by the interpolating support point -/

def slab (N : NormalChart X Y I) (K L : Set Y) (a b : ℝ) :=
  {z : ℝ × X | z.1 ∈ Ioc a b ∧ z.2 ∈ N.domain K L z.1}

def swept (N : NormalChart X Y I) (K L : Set Y) (a b : ℝ) (G : Y → ℝ) :=
  {z ∈ N.slab K L a b | z.1 ≤ G (N.u z.2)}

structure Layer (K L : Set Y) (F : Y → ℝ) (a b : ℝ) : Prop where
  lower : 0 < a
  upper : b < 1
  ordered : a ≤ b
  isolated : Separated K L a b F

structure Offset (F G : Y → ℝ) (a b : ℝ) : Prop where
  size : ∀ u : Y, ‖u‖ = 1 → G u ∈ Icc a b
  agrees : ∀ u w : Y, F u = F w → G u = G w

omit [Nontrivial Y] in
theorem Layer.time (h : Layer K L F a b) (hs : s ∈ Ioc a b) : s ∈ Ioo (0:ℝ) 1 :=
  ⟨h.lower.trans hs.1,hs.2.trans_lt h.upper⟩

namespace Pair
omit [FiniteDimensional ℝ X]

theorem at_inside (H : Pair K L) (hx : x ∈ N.domain K L s) :
    point K L s (N.u x) ∈ interior L :=
  (Gauge.inside H.second).mpr (sub_pos.mp hx)

theorem at_stage (H : Pair K L) (ht : t ∈ Ioo (0:ℝ) 1) (hx : x ∈ N.domain K L t) :
    N.position K L (t,x) ∈ stage K L t :=
  (H.stage_iff (Ioo_subset_Icc_self ht)).mpr
    ⟨interior_subset (H.at_inside hx),(H.point_face (Ioo_subset_Icc_self ht) (N.unit x)).1⟩

theorem ordered_time (H : Pair K L) (hs : s ∈ Ioo (0:ℝ) 1)
    (hx : x ∈ N.domain K L s) (hy : N.position K L (s,x) ∈ stage K L t) : s ≤ t :=
  le_of_not_gt fun h => H.stage_step (Ioo_subset_Ico_self hs) (N.unit x)
    (interior_subset (H.at_inside hx)) h hy

theorem injective (H : Pair K L) (h : Layer K L F a b) (N : NormalChart X Y I) :
    InjOn (N.position K L) (N.slab K L a b) := by
  rintro ⟨s,x⟩ ⟨hs,hx⟩ ⟨t,y⟩ ⟨ht,hy⟩ he
  change s ∈ Ioc a b at hs
  change t ∈ Ioc a b at ht
  have h₁ := H.ordered_time (h.time hs) hx (he.symm ▸ H.at_stage (h.time ht) hy)
  have h₂ := H.ordered_time (h.time ht) hy (he ▸ H.at_stage (h.time hs) hx)
  obtain rfl : s = t := h₁.antisymm h₂
  have h₃ := H.point_face (Ioo_subset_Icc_self (h.time hs)) (N.unit x)
  have h₄ := H.point_face (Ioo_subset_Icc_self (h.time hs)) (N.unit y)
  have hd := H.smooth_blend (h.time hs)
  obtain ⟨r,hr⟩ := hd.padded
  change point K L s (N.u x) = point K L s (N.u y) at he
  have hh := hr.unique hd.toSolid (N.unit x) (N.unit y) h₃ (he.symm ▸ h₄)
  have hxy := congrArg N.proj hh
  rw [N.inverse,N.inverse] at hxy
  rw [hxy]

theorem time_cut (H : Pair K L) (h : Layer K L F a b) (g : Offset F G a b)
    (hs : s ∈ Ioc a b) (hx : x ∈ N.domain K L s) :
    N.position K L (s,x) ∈ cut K L G ↔ s ≤ G (N.u x) := by
  have hi := interior_subset (H.at_inside hx)
  have ht := h.time hs
  constructor
  · intro hh
    have hp := H.gap_on ht.2 hx
    have he := hh.2 _ (N.unit x)
    have hw : ⟪N.u x,N.position K L (s,x)⟫ = level K L s (N.u x) :=
      H.point_pairing (N.ne_zero x) _
    rw [hw,← sub_nonneg,level_diff] at he
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left he hp)
  intro he
  refine ⟨hi,fun u hu => ?_⟩
  by_cases hc : F (N.u x) = F u
  · have hm : stage K L s ⊆ stage K L (G u) :=
      H.cut_mono (fun _ _ => he.trans_eq (g.agrees _ _ hc))
        (fun _ _ => (g.size u hu).2.trans h.upper.le)
    exact (hm (H.at_stage ht hx)).2 u hu
  exact h.isolated s (Ioc_subset_Icc_self hs) (G u) (g.size _ hu) _ _
    (N.unit x) hu hi hc

end Pair

end NormalChart
end Paper
end
