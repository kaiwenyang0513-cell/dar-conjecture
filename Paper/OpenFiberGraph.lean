module

public import Paper.FiberMean

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Chords
open Metric TopologicalSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {U : Set E} {x y z v : E} {f g : E → ℝ≥0∞} {s t δ : ℝ}

/-! ## Joint measurability from tests on fixed sections of an open convex set -/

omit [MeasurableSpace E] [BorelSpace E] in
theorem dense_ball (ho : IsOpen U) (hc : Convex ℝ U) (x : E) :
    x ∈ U ↔ ∃ n : ℕ, ∀ i, dist (denseSeq E i) x < 1/((n:ℝ)+1) → denseSeq E i ∈ U := by
  constructor
  · intro hx
    obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hr
    exact ⟨n,fun _ hi => hb (mem_ball.mpr (hi.trans hn))⟩
  rintro ⟨n,hn⟩
  let r := 1/((n:ℝ)+1)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨i,hi⟩ := (denseRange_denseSeq E).exists_mem_open isOpen_ball
    (show (ball x r).Nonempty from ⟨x,mem_ball_self hr⟩)
  have hu : (interior U).Nonempty := ⟨_,ho.interior_eq.symm ▸ hn i hi⟩
  apply interior_subset
  rw [← hc.interior_closure_eq_interior_of_nonempty_interior hu]
  apply mem_interior_iff_mem_nhds.mpr
  refine mem_of_superset (ball_mem_nhds x hr) fun y hy => Metric.mem_closure_iff.mpr ?_
  intro ε hε
  obtain ⟨j,hj⟩ := (denseRange_denseSeq E).exists_mem_open (isOpen_ball.inter isOpen_ball)
    (show (ball x r ∩ ball y ε).Nonempty from ⟨y,hy,mem_ball_self hε⟩)
  exact ⟨_,hn j hj.1,by rw [dist_comm]; exact hj.2⟩

theorem graph {A : Type*} [MeasurableSpace A] {D : A → Set E}
    (ho : ∀ a, IsOpen (D a)) (hc : ∀ a, Convex ℝ (D a))
    (hm : ∀ z, MeasurableSet {a | z ∈ D a}) :
    MeasurableSet {p : A × E | p.2 ∈ D p.1} := by
  let C (i n : ℕ) := {p : A × E | dist (denseSeq E i) p.2 < 1/((n:ℝ)+1)}
  have he : {p : A × E | p.2 ∈ D p.1} =
      ⋃ n, ⋂ i, (C i n)ᶜ ∪ Prod.fst ⁻¹' {a | denseSeq E i ∈ D a} := by
    ext p
    simp only [C,mem_ofPred_eq,mem_iUnion,mem_iInter,mem_union,mem_compl_iff,mem_preimage,
      ← imp_iff_not_or]
    exact dense_ball (ho _) (hc _) _
  rw [he]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun i =>
    (measurableSet_lt (measurable_const.dist measurable_snd) measurable_const).compl.union
      ((hm _).preimage measurable_fst)

end Chords
end Paper
end
