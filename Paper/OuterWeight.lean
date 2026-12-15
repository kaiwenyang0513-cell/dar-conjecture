module

public import Paper.Closest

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

open ConvexVol.Radial Metric SupportSets CutFamily

namespace Exterior
variable {x y u v : X} {t T : ℝ}

/-! ## Extending boundary tests to the exterior -/

structure Weight (D : Set X) (f : X → X → ℝ) : Prop where
  meas : Measurable (Function.uncurry f)
  cont : ContinuousOn (Function.uncurry f) (sphere (0:X) 1 ×ˢ frontier D)

def extension (hd : Solid D) (f : X → X → ℝ) :=
  Dᶜ.indicator (fun y => f (outward hd y) (foot hd y))

variable {f : X → X → ℝ}

theorem Weight.measurable (ha : Weight D f) (hd : Solid D) : Measurable (extension hd f) := by
  have hc : Measurable (outward hd) :=
    (measurable_id.sub (foot_continuous hd).measurable).norm.inv.smul
      (measurable_id.sub (foot_continuous hd).measurable)
  exact (ha.meas.comp (hc.prodMk (foot_continuous hd).measurable)).indicator hd.compact.measurableSet.compl

omit [MeasurableSpace X] [BorelSpace X] in
theorem test_bound (hd : Solid D)
    (hc : ContinuousOn (Function.uncurry f) (sphere (0:X) 1 ×ˢ frontier D)) :
    ∃ M, 0 ≤ M ∧ ∀ y, ‖extension hd f y‖ ≤ M := by
  have he : IsCompact (frontier D) := hd.compact.of_isClosed_subset isClosed_frontier
    (frontier_subset_closure.trans_eq hd.compact.isClosed.closure_eq)
  obtain ⟨M,hM⟩ := ((isCompact_sphere (0:X) 1).prod he).exists_bound_of_continuousOn hc
  refine ⟨max M 0,le_max_right _ _,fun y => ?_⟩
  by_cases hy : y ∈ D
  · simp [extension,hy]
  rw [extension,indicator_of_mem (show y ∈ Dᶜ from hy)]
  exact (hM (_,_) ⟨mem_sphere_zero_iff_norm.mpr (outward_unit hd hy),foot_boundary hd hy⟩).trans
    (le_max_left _ _)

omit [BorelSpace X] in
theorem Weight.trace (ha : Weight D f) (hd : Solid D) : Trace D (extension hd f) f := by
  intro x u h
  have h₁ := h.outer_tendsto hd
  have h₂ := (foot_continuous hd).continuousWithinAt (x:=x) (s:=Dᶜ)
  rw [ContinuousWithinAt,inside hd h.1.1] at h₂
  have h₃ : Tendsto (fun y => (outward hd y,foot hd y)) (𝓝[Dᶜ] x)
      (𝓝[sphere (0:X) 1 ×ˢ frontier D] (u,x)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨h₁.prodMk_nhds h₂,?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact ⟨mem_sphere_zero_iff_norm.mpr (outward_unit hd hy),foot_boundary hd hy⟩
  have hc := ha.cont (x:=(u,x)) ⟨mem_sphere_zero_iff_norm.mpr h.2.1,h.boundary hd⟩
  refine (hc.tendsto.comp h₃).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (indicator_of_mem hy _).symm

theorem Weight.limit [Nontrivial X] (ha : Weight D f) (hd : Window D) :
    Tendsto (fun t : ℝ => (∫ x in layer D t, extension hd.toSolid f x)/t)
      (𝓝[>] 0) (𝓝 (surface volume D f)) := by
  obtain ⟨_,_,hb⟩ := test_bound hd.toSolid ha.cont
  exact Exterior.limit hd (ha.measurable hd.toSolid) hb (ha.trace hd.toSolid)

end Exterior

end Paper
end
