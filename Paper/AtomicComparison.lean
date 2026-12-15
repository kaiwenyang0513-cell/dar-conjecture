module

public import Paper.AreaOrder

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

/-! ## Jensen's inequality on the cells of a common partition -/

variable {m : ℕ} {σ : Measure X} [IsFiniteMeasure σ]

theorem compare_finite {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    {P Q : Measure E} {A : Set E} (hf : A.Finite) (ha : ∀ᵐ x ∂P, x ∈ A)
    (h : ∀ x ∈ A, P {x} ≤ Q {x}) : P ≤ Q := by
  classical
  refine Measure.le_iff.mpr fun s _ => ?_
  let t := (hf.inter_of_left s).toFinset
  have he : (⋃ x ∈ t, ({x} : Set E)) = A ∩ s := by
    ext x
    simp [t]
  have hd : (t : Set E).PairwiseDisjoint fun x => ({x} : Set E) :=
    fun _ _ _ _ h => disjoint_singleton.mpr h
  have hm (ν : Measure E) : ν (A ∩ s) = ∑ x ∈ t, ν {x} := by
    rw [← he,measure_biUnion_finset hd (fun _ _ => measurableSet_singleton _)]
  have hp : P s ≤ P (A ∩ s) := measure_mono_ae
    (ha.mono fun _ hx hs => ⟨hx,hs⟩)
  apply hp.trans
  apply le_trans _ (measure_mono inter_subset_right : Q (A ∩ s) ≤ Q s)
  rw [hm,hm]
  exact Finset.sum_le_sum fun x hx => h _ ((show x ∈ A ∩ s by simpa [t] using hx).1)

theorem atomic (hk : Window K) (hl : Window L) (hr : m+1 = d) (hm : 0 < m)
    {A : Set X} (hf : A.Finite) (ha : ∀ᵐ x ∂σ, x ∈ A)
    (hu : ∀ x ∈ A, ‖x‖ = 1) (h : SubMass m (marginal K) (marginal L) σ) :
    σ ≤ marginal (K+L) := by
  apply compare_finite hf ha
  intro x hx
  have hh := atom_bm hk hl hr hm (hu x hx)
  have hp := pow_le_pow_left₀
    (add_nonneg (Real.rpow_nonneg measureReal_nonneg _) (Real.rpow_nonneg measureReal_nonneg _)) hh m
  rw [root_pow hm.ne' measureReal_nonneg] at hp
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
    ((h.cell hm {x}).trans hp)

theorem pushed (hk : Window K) (hl : Window L) (hr : m+1 = d) (hm : 0 < m)
    {T : X → X} (ht : Measurable T) (hf : (range T).Finite) (hu : ∀ x, ‖T x‖ = 1)
    {P Q : Measure X} (h : SubMass m P Q σ)
    (hp : P.map T ≤ marginal K) (hq : Q.map T ≤ marginal L) :
    σ.map T ≤ marginal (K+L) := by
  apply atomic hk hl hr hm hf _ _ ((h.map ht).enlarge hp hq)
  · rw [ae_map_iff (p:=fun x => x ∈ range T) ht.aemeasurable hf.measurableSet]
    exact Eventually.of_forall (fun x => mem_range_self x)
  · rintro _ ⟨x,rfl⟩
    exact hu x

end Area

end Paper
end
