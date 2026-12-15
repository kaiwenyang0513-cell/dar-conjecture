module

public import Paper.MatrixConvergence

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

open WithLp Module
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {b₀ c₀ z₀ : Y} {v : X} {t : ℝ}

open Matrix Compound
open scoped MatrixOrder
variable {I : Type*} [LinearOrder I] [Fintype I] {p m : ℕ}
    {O : Set Y}

/-! ## Continuous cutoffs decreasing in support toward a compact set -/

structure Cutoffs (O : Set Y) (f : ℕ → Y → ℝ) : Prop where
  cont : ∀ k, Continuous (f k)
  bound : ∀ k y, f k y ∈ Icc (0:ℝ) 1
  supp : ∀ k, Function.support (f k) ⊆ cthickening 1 O
  limit : ∀ y, Tendsto (fun k => f k y) atTop (𝓝 (O.indicator (fun _ => (1:ℝ)) y))

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem Cutoffs.exists (ho : IsCompact O) : ∃ f, Cutoffs O f := by
  let r (k : ℕ) : ℝ := 1/(k+1:ℝ)
  have hr (k) : 0 < r k := by unfold r; positivity
  have hs (k) : Disjoint O (thickening (r k) O)ᶜ :=
    disjoint_compl_right_iff_subset.mpr (self_subset_thickening (hr k) O)
  choose f h₁ h₀ _ hb using fun k => exists_continuous_one_zero_of_isCompact ho
    isOpen_thickening.isClosed_compl (hs k)
  refine ⟨fun k => f k,fun k => (f k).continuous,hb,?_,?_⟩
  · intro k y hy
    have hm : y ∈ thickening (r k) O := by_contra fun hn => hy (h₀ k hn)
    exact thickening_subset_cthickening_of_le
      (show r k ≤ 1 by unfold r; rw [div_le_one (by positivity)]; simp) O hm
  intro y
  apply EventuallyEq.tendsto
  by_cases hy : y ∈ O
  · filter_upwards with k
    rw [indicator_of_mem hy]
    exact h₁ k hy
  obtain ⟨δ,hδ,hd⟩ := Metric.isOpen_iff.mp ho.isClosed.isOpen_compl y hy
  have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with k hk
  rw [indicator_of_notMem hy]
  apply h₀
  intro h
  obtain ⟨z,hz,hd'⟩ := mem_thickening_iff.mp h
  exact hd (mem_ball.mpr (by rw [dist_comm]; exact hd'.trans hk)) hz

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem Cutoffs.compact {f : ℕ → Y → ℝ} (h : Cutoffs O f)
    (ho : IsCompact O) (k : ℕ) : HasCompactSupport (f k) :=
  HasCompactSupport.of_support_subset_isCompact ho.cthickening (h.supp k)

end Sections
end Paper
end
