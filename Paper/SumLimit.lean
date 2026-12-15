module

public import Paper.Approximation
public import Paper.MovingRays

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

/-! ## Hausdorff convergence in full space and a uniform inner ball -/

omit [MeasurableSpace X] [BorelSpace X]
variable (A : Approximation s K L Z)

def packed (hd : Solid D) : NonemptyCompacts X := ⟨⟨D,hd.compact⟩,hd.ne⟩
def shapes (i : ℕ) : NonemptyCompacts X :=
  ⟨⟨A.body i,(poly_rep (A.v i)).compact⟩,(poly_rep (A.v i)).ne⟩

omit [FiniteDimensional ℝ X] in
theorem full_observed (D Z : Set X) : (Frame.fullSpace X).observed D Z = D+Z := by
  change id '' (D+Z) = D+Z
  exact image_id _

omit [FiniteDimensional ℝ X] in
theorem windows (hd : Window D) (a : ℝ) (i : ℕ) : Window (D + a • A.body i) :=
  Frame.poly_shape hd a (A.v i)

theorem bodies (hz : Solid Z) : Tendsto A.shapes atTop (𝓝 (packed hz)) :=
  tendsto_iff_dist_tendsto_zero.mpr (A.hausdorff hz)

theorem sums (hd : Window D) (hz : Window Z) (ha : 0 < a) :
    Tendsto (fun i => packed (A.windows hd a i).toSolid) atTop
      (𝓝 (packed (hd.add (hz.smul ha)).toSolid)) := by
  let H := fun B : NonemptyCompacts X => NonemptyCompacts.map
    (fun x : X => a • x) (continuous_const.smul continuous_id) B
  have hc : Continuous H := (continuous_const.smul continuous_id).nonemptyCompacts_map
  have he {B : Set X} (hB : Solid (D+a • B)) (h : NonemptyCompacts X) (hb : (h : Set X) = B) :
      packed hB = Selection.sum (packed hd.toSolid) (H h) := by
    apply NonemptyCompacts.ext
    rw [Selection.sum_coe,show (H h : Set X) = a • B by rw [← hb];rfl]
    rfl
  have ht := Selection.sum_limit (tendsto_const_nhds (x:=packed hd.toSolid))
    ((hc.tendsto _).comp (A.bodies hz.toSolid))
  have h₁ (i) := he (A.windows hd a i).toSolid (A.shapes i) rfl
  have h₂ := he (hd.add (hz.smul ha)).toSolid (packed hz.toSolid) rfl
  simp_rw [h₁,h₂]
  exact ht

omit [FiniteDimensional ℝ X] in
theorem height_sum (hd : Window D) (ha : 0 ≤ a) (i : ℕ) (u : X) :
    ht (D+a • A.body i) u = ht D u + a * zonal (A.v i) u :=
  congrFun ((represents_solid hd.toSolid).sum ((poly_rep (A.v i)).scale ha)).height u

omit [FiniteDimensional ℝ X] in
theorem lower (hd : Window D) (ha : 0 ≤ a) (i : ℕ) (u : X) :
    ht D u ≤ ht (D+a • A.body i) u := by
  rw [A.height_sum hd ha]
  exact le_add_of_nonneg_right (mul_nonneg ha (Finset.sum_nonneg fun _ _ => abs_nonneg _))

variable [Nontrivial X]

set_option maxHeartbeats 600000 in
theorem limit_project (hd : Window D) (hz : Window Z) (ha : 0 < a) (hx : x ≠ 0) :
    Tendsto (fun i => project (D+a • A.body i) x) atTop (𝓝 (project (D+a • Z) x)) := by
  have h := Selection.project_limit (A.sums hd hz ha) (A.windows hd a) (hd.add (hz.smul ha)) hx
  exact h

end Approximation

end Label

end Paper
end
