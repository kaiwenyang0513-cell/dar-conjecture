module

public import Paper.SumLimit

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

namespace Label
open Real Scalar
variable {s : ℝ} {m j : ℕ}

namespace Approximation
open Side TopologicalSpace Zonoid Exterior
open scoped ContDiff
variable {Z O : Set X} {a : ℝ} {x u : X} {w : X → ℝ}

/-! ## Convergence of the recorded positions -/

omit [MeasurableSpace X] [BorelSpace X]
variable (A : Approximation s K L Z)

def locate (D : Set X) (a : ℝ) (i : ℕ) := (Frame.fullSpace X).record D (a • A.body i)

omit [FiniteDimensional ℝ X] in
theorem spec (hd : Window D) (a : ℝ) {i : ℕ} (hx : x ∈ frontier (D + a • A.body i)) :
    A.locate D a i x ∈ D ∧ ∃ z ∈ A.body i, A.locate D a i x + a • z = x := by
  have hc := (A.windows hd a i).compact
  rw [← full_observed] at hc hx
  obtain ⟨h₁,_,⟨z,hz,rfl⟩,he⟩ := Frame.record_spec hc hx
  exact ⟨h₁,z,hz,he⟩

omit [FiniteDimensional ℝ X] in
theorem split (hd : Window D) (ha : 0 < a) {i : ℕ} (hu : ‖u‖ = 1)
    (hx : x ∈ face (D + a • A.body i) u) :
    ∃ z ∈ face (A.body i) u, A.locate D a i x = x - a • z := by
  obtain ⟨hm,z,hz,he⟩ := A.spec hd a (Gauge.boundary (A.windows hd a i).toSolid hx
    (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)))
  refine ⟨z,⟨hz,?_⟩,eq_sub_iff_add_eq.mpr he⟩
  have ht := hx.2
  rw [← he,inner_add_right,real_inner_smul_right,A.height_sum hd ha.le] at ht
  rw [A.height]
  exact le_antisymm ((poly_rep _).upper _ _ hz)
    (le_of_mul_le_mul_left (by linarith only [hd.le u hm,ht]) ha)

set_option maxHeartbeats 600000 in
theorem record_limit (hd : Window D) (hz : Solid Z) (ha : 0 < a)
    (hf : DifferentiableAt ℝ (ht Z) u) (hu : ‖u‖ = 1) {U Y : ℕ → X}
    (hn : Tendsto U atTop (𝓝 u)) (hy : Tendsto Y atTop (𝓝 x))
    (h : ∀ i, ‖U i‖ = 1 ∧ Y i ∈ face (D+a • A.body i) (U i)) :
    Tendsto (fun i => A.locate D a i (Y i)) atTop (𝓝 (x-a • Face.point Z u)) := by
  choose z hm he using fun i => A.split hd ha (h i).1 (h i).2
  have ht : Tendsto z atTop (𝓝 (Face.point Z u)) :=
    Selection.point_limit (A.bodies hz) hz hf hu hn hm
  exact (hy.sub (ht.const_smul a)).congr (fun i => (he i).symm)

variable [Nontrivial X]

set_option maxHeartbeats 600000 in
theorem normal_limit (hd : Window D) (hz : Window Z) (ha : 0 < a)
    (hx : x ≠ 0) {U : ℕ → X} (hr : Regular (D+a • Z) (project (D+a • Z) x) u)
    (h : ∀ i, Regular (D+a • A.body i) (project (D+a • A.body i) x) (U i)) :
    Tendsto U atTop (𝓝 u) := by
  have hp := A.limit_project hd hz ha hx
  exact Selection.normal_limit (A.sums hd hz ha) hp hr (fun i => ⟨(h i).2.1,(h i).1⟩)

end Approximation

end Label

end Paper
end
