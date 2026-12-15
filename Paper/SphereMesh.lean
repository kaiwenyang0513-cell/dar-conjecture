module

public import Paper.InverseContinuity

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

open ConvexVol.Radial Metric SupportSets CutFamily Sections
namespace Area
variable [Nontrivial X] {u x y z : X} {t s a b c r : ℝ}

open Equality
variable {φ : X → ℝ} {σ τ : Measure X}

variable [IsFiniteMeasure σ] [IsFiniteMeasure τ]

/-! ## Common finite Borel partitions of the sphere -/

def meshSize (n : ℕ) : ℝ := 1/(n+1:ℝ)

theorem mesh_pos (n : ℕ) : 0 < meshSize n := by unfold meshSize; positivity

structure Mesh (X : Type*) [NormedAddCommGroup X] [MeasurableSpace X] where
  send : ℕ → X → X
  meas : ∀ n, Measurable (send n)
  finite : ∀ n, (range (send n)).Finite
  unit : ∀ n x, ‖send n x‖ = 1
  close : ∀ n x, ‖x‖ = 1 → dist x (send n x) ≤ meshSize n

namespace Mesh

omit [FiniteDimensional ℝ X] in
theorem pick {T : Set X} (hf : T.Finite) (ht : T ⊆ sphere (0:X) 1) (r : ℝ) :
    ∃ f : X → X, Measurable f ∧ (range f).Finite ∧ (∀ x, ‖f x‖ = 1) ∧
      ∀ x ∈ ⋃ y ∈ T, ball y r, dist x (f x) < r := by
  classical
  induction T, hf using Set.Finite.induction_on with
  | empty =>
    obtain ⟨z,hz⟩ := (show (sphere (0:X) 1).Nonempty from NormedSpace.sphere_nonempty.mpr zero_le_one)
    exact ⟨fun _ => z,measurable_const,by simp,fun _ => mem_sphere_zero_iff_norm.mp hz,by simp⟩
  | @insert y T _ _ ih =>
    obtain ⟨f,hm,hf,hu,hc⟩ := ih ((subset_insert _ _).trans ht)
    let g (x : X) := if x ∈ ball y r then y else f x
    refine ⟨g,Measurable.ite isOpen_ball.measurableSet measurable_const hm,
      (hf.insert y).subset ?_,fun x => ?_,fun x hx => ?_⟩
    · rintro _ ⟨x,rfl⟩
      unfold g
      split
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ (mem_range_self _)
    · unfold g
      split
      · exact mem_sphere_zero_iff_norm.mp (ht (mem_insert _ _))
      · exact hu x
    · unfold g
      split
      · exact mem_ball.mp ‹_›
      obtain ⟨w,hw,he⟩ := mem_iUnion₂.mp hx
      rcases mem_insert_iff.mp hw with rfl|hw
      · contradiction
      exact hc x (mem_iUnion₂.mpr ⟨_,hw,he⟩)

theorem nonempty (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [Nontrivial X] :
    Nonempty (Mesh X) := by
  choose T hs hf hh using fun n => (isCompact_sphere (0:X) 1).finite_cover_balls (mesh_pos n)
  choose f hm hF hu hc using fun n => pick (hf n) (hs n) (meshSize n)
  exact ⟨f,hm,hF,hu,fun n x hx => (hc n x (hh n (mem_sphere_zero_iff_norm.mpr hx))).le⟩

variable (T : Mesh X)

omit [Nontrivial X] [FiniteDimensional ℝ X] [BorelSpace X] [InnerProductSpace ℝ X] in
theorem limit (hx : ‖x‖ = 1) : Tendsto (fun n => T.send n x) atTop (𝓝 x) := by
  have ht : Tendsto meshSize atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => dist_nonneg)
    (fun n => (dist_comm _ _).le.trans (T.close n x hx))

end Mesh

end Area

end Paper
end
