module

public import Paper.BasisSlices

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

namespace Coordinate
open WithLp Compound DirectionsLemma
variable {k m n : ℕ} {v : Fin k → X} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y]

open Module
variable {G : Generators K L} {C : Split X k m}

namespace Band
variable (B : Band G)

omit [BorelSpace X]

/-! ## Locality for signed coordinates by adding a large multiple of the total -/

theorem position_sum (A : G.Axes u B.split.project) (p : Param B.k) :
    ∑ i, B.coordinates p i • B.position A (B.base.val i) = B.position A p := by
  simpa only [map_sum,map_smul] using! congrArg (B.position A) (B.base.val.sum_repr p)

theorem shifted_support {p : Param B.k} (hu : u ∈ B.valid p)
    (A : G.Axes u B.split.project) {t : ℝ} (ht : 0 ≤ t) (hc : ∀ i, 0 < B.coordinates p i+t) :
    ∃ z, Supports (B.sliceAt p + t • B.total) (B.slopeAt u) z ∧
      Supports (B.mix (fun i => B.coordinates p i+t)) (B.slopeAt u) z := by
  refine ⟨_,(B.at_point A hu).add_multiple (B.total_support A hu.1) ht,?_⟩
  have hh := B.mix_support A hu.1 hc
  simp only [add_smul,Finset.sum_add_distrib,← Finset.smul_sum,B.position_sum] at hh
  exact hh

theorem eventually_positive (p : Param B.k) :
    ∀ᶠ t in atTop, ∀ i, 0 < B.coordinates p i+t := by
  apply eventually_all.mpr
  intro i
  filter_upwards [eventually_gt_atTop (-B.coordinates p i)] with t ht
  linarith

theorem shifted_faces (p : Param B.k) :
    ∀ᶠ t in atTop, ∀ w ∈ B.split.slope '' B.valid p,
      face (B.sliceAt p + t • B.total) (Split.vertical w) =
        face (B.mix (fun i => B.coordinates p i+t)) (Split.vertical w) := by
  filter_upwards [eventually_ge_atTop (0:ℝ),B.eventually_positive p] with t ht hc
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨A⟩ := B.axes hu.1
  obtain ⟨_,h₁,h₂⟩ := B.shifted_support hu A ht hc
  exact h₁.unique.trans h₂.unique.symm

theorem segment_faces {p q : Param B.k} (hp : u ∈ B.active p) (hq : u ∈ B.active q)
    (ht : 0 ≤ r) : u ∈ B.active (p+r • q) ∧
      face (B.sliceAt p + r • B.sliceAt q) (B.slopeAt u) =
        face (B.sliceAt (p + r • q)) (B.slopeAt u) := by
  have hr : u ∈ B.active (p+r • q) := by
    refine ⟨hp.1,?_⟩
    rcases ht.eq_or_lt with h₀|ht
    · subst r; rw [zero_smul,add_zero]; exact hp.2
    exact (G.cone _ _).add hp.2 ((G.cone _ _).scale hq.2 ht)
  obtain ⟨A⟩ := B.axes hp.1
  have h₁ := (B.at_point A (B.active_valid _ hp)).add_multiple
    (B.at_point A (B.active_valid _ hq)) ht
  have h₂ := B.at_point A (B.active_valid _ hr)
  rw [map_add,map_smul] at h₂
  exact ⟨hr,h₁.unique.trans h₂.unique.symm⟩

end Band

end Coordinate

end Sections
end Paper
end
