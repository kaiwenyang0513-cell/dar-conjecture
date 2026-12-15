module

public import Paper.ChordPairs

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Chords
open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {U : Set E} {x y z v : E} {f g : E → ℝ≥0∞} {s t δ : ℝ}

open Sweep Compound
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [Nontrivial Y] [MeasurableSpace Y] [BorelSpace Y] {K L : Set Y} {T : ℝ}
    {J : Type*} [LinearOrder J] [Fintype J] {e : OrthonormalBasis J ℝ Y} {p : ℕ}
    {β : Y → Idx J p → ℝ} {k : ℕ → ℕ} {W : Y → ℝ≥0∞} {F : E → Y}

/-! ## Affinely parametrized fibers of the joint gradient -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem longer (ho : IsOpen U) (hu : Convex ℝ U) (hx : x ∈ U) (hy : y ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc (-δ) (1+δ), x+t • (y-x) ∈ U := by
  let V := (fun t : ℝ => x+t • (y-x)) ⁻¹' U
  have hv : IsOpen V := ho.preimage (by fun_prop)
  have hi : Icc (0:ℝ) 1 ⊆ V := fun _ ht => hu.add_smul_sub_mem hx hy ht
  obtain ⟨δ,hδ,hd⟩ := isCompact_Icc.exists_cthickening_subset_open hv hi
  refine ⟨δ,hδ,fun t ht => hd ?_⟩
  rcases le_total t 0 with h|h
  · apply mem_cthickening_of_dist_le _ (0:ℝ) δ _ (left_mem_Icc.mpr zero_le_one)
    rw [Real.dist_eq,sub_zero,abs_of_nonpos h]
    linarith [ht.1]
  rcases le_total 1 t with h'|h'
  · apply mem_cthickening_of_dist_le _ (1:ℝ) δ _ (right_mem_Icc.mpr zero_le_one)
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h')]
    linarith [ht.2]
  exact self_subset_cthickening _ ⟨h,h'⟩

structure Fiber (K L : Set Y) (T : ℝ) (U : Set E) (F : E → Y) : Prop where
  opened : IsOpen U
  convex : Convex ℝ U
  inside : MapsTo F U (region K L T)
  affine : ∀ x ∈ U, ∀ y ∈ U, ∀ t : ℝ, x+t • (y-x) ∈ U →
    F (x+t • (y-x)) = along (F x) (F y-F x) t
  same : ∀ x ∈ U, ∀ y ∈ U, gradient K L (F y) = gradient K L (F x)

omit [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Fiber.line (h : Fiber K L T U F) (hx : x ∈ U) (hy : y ∈ U) :
    ∃ δ, Ruling K L T (F x) (F y-F x) δ := by
  obtain ⟨δ,hδ,hd⟩ := longer h.opened h.convex hx hy
  refine ⟨δ,hδ,fun t ht => ?_,fun t ht => ?_⟩
  · rw [← h.affine x hx y hy t (hd t ht)]
    exact h.inside (hd t ht)
  rw [← h.affine x hx y hy t (hd t ht)]
  exact h.same _ hx _ (hd t ht)

end Chords
end Paper
end
