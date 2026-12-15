module

public import Paper.AxesBorel
public import Paper.ConeGeometry
public import Paper.RationalBasis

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

/-! ## Borel cells with a common choice of coordinates and rational basis -/

abbrev Param (k : ℕ) := ℝ × ℝ × Rn k
abbrev Base (k : ℕ) := Samples.Pool (Param k) (k+2)

theorem param_rank (k : ℕ) : finrank ℝ (Param k) = k+2 := by
  change finrank ℝ (ℝ × ℝ × Rn k) = _
  rw [finrank_prod,finrank_prod,finrank_self,finrank_euclideanSpace_fin]
  omega

def cell (G : Generators K L) (C : Split X k m) (b : Base k) : Set X :=
  {u | (‖u‖ = 1 ∧ Nonempty (G.Axes u C.project)) ∧ (1:ℝ)/2 < ⟪u,C.e⟫ ∧
    ∀ i, b.val i ∈ G.region u C.project}

theorem fixed_measurable (G : Generators K L) (C : Split X k m) (p : Param k) :
    MeasurableSet {u | ‖u‖ = 1 ∧ p ∈ G.region u C.project} := by
  by_cases hp : G.inside p.1 p.2.1
  · have he : {u | ‖u‖ = 1 ∧ p ∈ G.region u C.project} =
        (fun u : X => (u,p.2.2)) ⁻¹'
          {z | ‖z.1‖ = 1 ∧ z.2 ∈ interior (C.project '' face (G.body p.1 p.2.1) z.1)} := by
      ext u
      simp only [Generators.region,mem_ofPred_eq,hp,true_and,mem_preimage,Generators.closedFace]
    rw [he]
    exact (FaceBorel.inside (G.window hp).toSolid C.project).preimage
      (measurable_id.prodMk measurable_const)
  · simp [Generators.region,hp]

theorem cell_measurable (G : Generators K L) (C : Split X k m) (b : Base k) :
    MeasurableSet (cell G C b) := by
  have he : cell G C b =
      {u | ‖u‖ = 1 ∧ Nonempty (G.Axes u C.project)} ∩
      {u | (1:ℝ)/2 < ⟪u,C.e⟫} ∩ ⋂ i, {u | ‖u‖ = 1 ∧ b.val i ∈ G.region u C.project} := by
    ext u
    simp only [cell,mem_ofPred_eq,mem_inter_iff,mem_iInter]
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,fun i => ⟨h.1.1,h.2.2 i⟩⟩,
      fun h => ⟨h.1.1,h.1.2,fun i => (h.2 i).2⟩⟩
  rw [he]
  exact ((FaceBorel.axes G C.project).inter
    (isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet).inter
    (MeasurableSet.iInter fun i => fixed_measurable G C _)

omit [MeasurableSpace X] [BorelSpace X] in
theorem choose_basis (hu : ‖u‖ = 1) (hc : C.covers G u) :
    ∃ b, u ∈ cell G C b := by
  obtain ⟨A⟩ := hc.2
  obtain ⟨x,hx⟩ := A.inputs.nonempty_left
  obtain ⟨b,hb⟩ := Samples.basis (param_rank k) (G.isOpen u C.project)
    ⟨_, A.inputs.left hx⟩
  exact ⟨b,⟨hu,hc.2⟩,hc.1,hb⟩

end Coordinate

end Sections
end Paper
end
