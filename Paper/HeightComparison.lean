module

public import Paper.CombineSections
public import Paper.SectionJet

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

open Homogeneous
open scoped MatrixOrder
variable {p q : Param B.k} {j : ℕ} {w : Rn B.m}

/-! ## Exact zeroth-order agreement and the upper-graph comparison -/

omit [BorelSpace X]

def height (w : Rn B.m) (p : Param B.k) := B.chart.displaced (B.sliceAt p) (B.horizontal p w)

theorem height_zero (hw : w ∈ B.closedLabels p) :
    B.height w p 0 = -⟪B.chart.e,B.lifted p w⟫ := by
  rw [← B.lift_graph hw,B.chart.last,neg_neg,height,Upper.displaced,add_zero]

theorem height_linear (hp : w ∈ B.closedLabels p) (hq : w ∈ B.closedLabels q)
    (hz : w ∈ B.closedLabels (a • p+b • q)) :
    B.height w (a • p+b • q) 0 = a * B.height w p 0+b * B.height w q 0 := by
  rw [B.height_zero hp,B.height_zero hq,B.height_zero hz,B.lifted_sum,
    inner_add_right,real_inner_smul_right,real_inner_smul_right]
  ring

theorem graph_near (hu : u ∈ B.valid p) (v : Rn B.m) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), B.chart.graph (B.sliceAt p)
      (B.horizontal p (B.split.slope u)+r • v) ∈ B.sliceAt p := by
  have ho := (B.lift_gradient (show B.split.slope u ∈ B.closedLabels p from ⟨_,hu,rfl⟩)).1
  have hc : Tendsto (fun r : ℝ => B.horizontal p (B.split.slope u)+r • v)
      (𝓝[>] 0) (𝓝 (B.horizontal p (B.split.slope u))) := by
    simpa only [zero_smul,add_zero] using
      (show Continuous (fun r : ℝ => B.horizontal p (B.split.slope u)+r • v)
        by fun_prop).continuousWithinAt (s:=Ioi (0:ℝ)) (x:=0) |>.tendsto
  filter_upwards [hc.eventually (isOpen_interior.mem_nhds ho)] with r hr
  exact B.chart.graph_mem (B.regular ⟨_,hu⟩).toSolid (interior_subset hr)

theorem graph_comparison (hp : u ∈ B.valid p) (hq : u ∈ B.valid q)
    (hz : u ∈ B.valid (a • p+b • q)) (ha : 0 < a) (hb : 0 < b)
    (v g : Rn B.m) : ∀ᶠ r in 𝓝[>] (0:ℝ),
      B.height (B.split.slope u) (a • p+b • q) (r • (a • v+b • g)) ≤
        a * B.height (B.split.slope u) p (r • v) + b * B.height (B.split.slope u) q (r • g) := by
  filter_upwards [B.graph_near hp v,B.graph_near hq g] with r hr hs
  have he := B.chart.upper (B.regular ⟨_,hz⟩).toSolid
    (B.combine_mem hp.2.1 hq.2.1 ha hb hr hs)
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,
    B.chart.last,B.chart.last,map_add,map_smul,map_smul,B.chart.first,B.chart.first] at he
  simp only [height,Upper.displaced,B.horizontal_sum]
  rw [smul_add r,smul_comm r a,smul_comm r b,add_add_add_comm,
    ← smul_add,← smul_add]
  linarith only [he]

end Band

end Coordinate

end Sections
end Paper
end
