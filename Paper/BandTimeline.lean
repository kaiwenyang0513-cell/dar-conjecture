module

public import Paper.OpenFiberGraph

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

open Equality Sections.Windows
open Coordinate Compound Sweep
namespace Sections.Coordinate.Band

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] {K L : Set Y} {G : Generators K L}
    (B : Band G) {u : Y} {γ T s t : ℝ} {z z' : ℝ × Rn B.k}

/-! ## Time and free coordinates on a face with prescribed normal -/

def timeline {k : ℕ} (γ : ℝ) (z : ℝ × Rn k) : Param k :=
  (γ*(1-z.1),z.1,z.2)

def location (γ : ℝ) (u : Y) (z : ℝ × Rn B.k) := B.record u (timeline γ z)

def cellDomain (γ T : ℝ) (u : Y) :=
  {z : ℝ × Rn B.k | z.1 ∈ Ioo (0:ℝ) T ∧ u ∈ B.active (timeline γ z) ∧
    B.location γ u z ∈ interior L}

theorem timeline_cont {k : ℕ} (γ : ℝ) : Continuous (timeline (k:=k) γ) := by
  unfold timeline
  fun_prop

omit [BorelSpace Y] in
theorem location_cont (γ : ℝ) (u : Y) : Continuous (B.location γ u) :=
  (B.record u).continuous.comp (timeline_cont _)

theorem location_meas (γ : ℝ) : Measurable (Function.uncurry (B.location γ)) :=
  B.measurable_lift measurable_fst ((timeline_cont _).measurable.comp measurable_snd)

omit [BorelSpace Y] in
theorem domain_open (γ T : ℝ) (u : Y) : IsOpen (B.cellDomain γ T u) := by
  by_cases hu : u ∈ B.M
  · have he : B.cellDomain γ T u = Prod.fst ⁻¹' Ioo (0:ℝ) T ∩
        (timeline γ ⁻¹' G.region u B.split.project ∩ B.location γ u ⁻¹' interior L) := by
      ext z
      simp [cellDomain,active,hu]
    rw [he]
    exact (isOpen_Ioo.preimage continuous_fst).inter
      (((G.isOpen u B.split.project).preimage (timeline_cont _)).inter
        (isOpen_interior.preimage (B.location_cont _ _)))
  simp [cellDomain,active,hu]

omit [BorelSpace Y] in
theorem domain_convex (hl : Convex ℝ L) (γ T : ℝ) (u : Y) : Convex ℝ (B.cellDomain γ T u) := by
  intro z hz w hw a b ha hb he
  have hm : timeline γ (a • z + b • w) = a • timeline γ z + b • timeline γ w := by
    refine Prod.ext ?_ (Prod.ext rfl rfl)
    change γ * (1-(a*z.1+b*w.1)) = a*(γ*(1-z.1))+b*(γ*(1-w.1))
    linear_combination -γ*he
  refine ⟨convex_Ioo _ _ hz.1 hw.1 ha hb he,⟨hz.2.1.1,?_⟩,?_⟩
  · rw [hm]
    exact (G.cone u B.split.project).convex hz.2.1.2 hw.2.1.2 ha hb he
  rw [location,hm,map_add,map_smul,map_smul]
  exact hl.interior hz.2.2 hw.2.2 ha hb he

theorem domain_meas (hl : Convex ℝ L) (γ T : ℝ) :
    MeasurableSet {p : Y × (ℝ × Rn B.k) | p.2 ∈ B.cellDomain γ T p.1} := by
  apply Chords.graph (B.domain_open γ T) (B.domain_convex hl γ T)
  intro z
  have hm : Measurable (fun u => B.location γ u z) :=
    B.measurable_lift measurable_id measurable_const
  by_cases ht : z.1 ∈ Ioo (0:ℝ) T
  · simp only [cellDomain,mem_ofPred_eq,ht,true_and]
    exact (B.active_measurable _).inter (isOpen_interior.measurableSet.preimage hm)
  simp only [cellDomain,mem_ofPred_eq,ht,false_and,ofPred_false,MeasurableSet.empty]

end Sections.Coordinate.Band
end Paper
end
