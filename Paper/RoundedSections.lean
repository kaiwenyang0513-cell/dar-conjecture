module

public import Paper.SlicePadding

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {K L D : Set X} {μ : Measure X} [μ.IsAddHaarMeasure]

local notation "d" => Module.finrank ℝ X

namespace Sections
open ConvexVol.Radial Metric SupportSets CutFamily
variable {P Q R : Set X} {s γ ε η a b α β r : ℝ} {N : ℕ} [NeZero N] {U : Rotation X N}
    {u x y z : X}

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {A B : Set Y} {v w ξ : Y}

/-! ## Positive combinations of regular sections -/

structure Rounded (A : Set Y) : Prop extends Solid A where
  padded : ∃ r, Padded A r

structure Supports (A : Set Y) (ξ v : Y) : Prop extends Rounded A where
  unique : face A ξ = {v}

theorem Rounded.add (h : Rounded A) (g : Rounded B) : Rounded (A+B) := by
  obtain ⟨x,hx⟩ := h.full
  obtain ⟨y,hy⟩ := g.ne
  obtain ⟨r,hr⟩ := g.padded
  exact ⟨⟨h.compact.add g.compact,h.convex.add g.convex,
    ⟨_,interior_sum hx hy⟩⟩,⟨_,hr.add h.toSolid⟩⟩

theorem Rounded.smul (h : Rounded A) (hr : 0 < r) : Rounded (r • A) := by
  obtain ⟨s,hs⟩ := h.padded
  exact ⟨⟨h.compact.smul _,h.convex.smul _,
    by rw [interior_smul₀ hr.ne']; exact h.full.smul_set⟩,⟨_,hs.smul hr⟩⟩

theorem Supports.add (h : Supports A ξ v) (g : Supports B ξ w) :
    Supports (A+B) ξ (v+w) := by
  refine ⟨h.toRounded.add g.toRounded,?_⟩
  rw [Face.sum h.toSolid g.toSolid,h.unique,g.unique,singleton_add_singleton]

theorem Supports.smul (h : Supports A ξ v) (hr : 0 < r) : Supports (r • A) ξ (r • v) := by
  refine ⟨h.toRounded.smul hr,?_⟩
  rw [Face.scale h.toSolid hr,h.unique,smul_set_singleton]

theorem Supports.add_multiple (h : Supports A ξ v) (g : Supports B ξ w) (hr : 0 ≤ r) :
    Supports (A+r • B) ξ (v+r • w) := by
  rcases hr.eq_or_lt with hz|hr
  · subst r
    rw [zero_smul_set g.ne,zero_smul,add_zero,add_zero]
    exact h
  exact h.add (g.smul hr)

theorem Supports.sum {ι : Type*} [Fintype ι] [Nonempty ι] {D : ι → Set Y} {f : ι → Y}
    (h : ∀ i, Supports (D i) ξ (f i)) : Supports (∑ i, D i) ξ (∑ i, f i) := by
  classical
  suffices ∀ s : Finset ι, s.Nonempty → Supports (∑ i ∈ s, D i) ξ (∑ i ∈ s, f i) from
    this _ Finset.univ_nonempty
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun hn => (Finset.not_nonempty_empty hn).elim
  | @insert i s hi ih =>
    intro _
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    rcases s.eq_empty_or_nonempty with rfl|hn
    · simpa only [Finset.sum_empty,add_zero] using h i
    exact (h i).add (ih hn)

end Sections
end Paper
end
