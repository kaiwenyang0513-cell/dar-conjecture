module

public import Paper.AverageBounds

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

open TopologicalSpace
omit [MeasurableSpace X] [BorelSpace X]

namespace Rotations
open scoped ContDiff

variable {I : Type*} [Fintype I] (b : OrthonormalBasis I ℝ X)
    {g h : GroupOf X} {f : GroupOf X → ℝ}

/-! ## Hausdorff convergence of the regularizations -/

theorem round_close (hd : Solid D) :
    Tendsto (fun n => hausdorffDist (roundedAverage b D n) D) atTop (𝓝 0) := by
  obtain ⟨M,hm,hM⟩ := support_lip hd
  have hr : Tendsto radius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht := hr.add ((displacement_limit b).mul_const M)
  rw [zero_mul,add_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => hausdorffDist_nonneg)
  intro n
  have hn := radius_pos n
  have he := add_nonneg hn.le
    (mul_nonneg (mean_nonneg b n (f:=displacement) (fun _ => norm_nonneg _)) hm)
  refine hausdorffDist_le_of_mem_dist he
    (Zonoid.near (round_rep b hd n) (represents_solid hd) he ?_)
    (Zonoid.near (represents_solid hd) (round_rep b hd n) he ?_)
  · intro w
    linarith only [(abs_le.mp (avg_bound b hd hm hM n w)).2]
  intro w
  linarith only [(abs_le.mp (avg_bound b hd hm hM n w)).1,mul_nonneg hn.le (norm_nonneg w)]

theorem round_approaches (hd : Solid D) :
    Approaches (roundedAverage b D) D := by
  let pack (K : Set X) (h : Solid K) : NonemptyCompacts X := ⟨⟨K,h.compact⟩,h.ne⟩
  exact ⟨fun n => pack _ (round_solid b hd n),pack _ hd,fun _ => rfl,rfl,
    tendsto_iff_dist_tendsto_zero.mpr (round_close b hd)⟩

theorem smooth_ball (ha : 0 < a) : SmoothBody (a • ballRef X) := by
  refine ⟨⟨(ball_window.smul ha).toSolid,⟨a,ha,({0}:Set X),isCompact_singleton,
    convex_singleton _,singleton_nonempty _,add_zero _ |>.symm⟩⟩,fun u hu => ?_⟩
  rw [show ht (a • ballRef X) = fun w : X => a * ‖w‖ from funext fun w =>
    by rw [Face.height_scale ball_window.toSolid ha.le,ball_height]]
  exact contDiffAt_const.mul (contDiffAt_id.norm ℝ hu)

theorem keep_half (hp : Padded D a) :
    ∃ K, Solid K ∧ D = (a/2) • ballRef X + K := by
  obtain ⟨ha,C,hc,hv,⟨z,hz⟩,rfl⟩ := hp
  have h := ball_window.smul (X:=X) (half_pos ha)
  refine ⟨(a/2) • ballRef X + C,⟨h.compact.add hc,h.convex.add hv,⟨_,interior_sum h.zero hz⟩⟩,?_⟩
  rw [← add_assoc,← (ball_window (X:=X)).convex.add_smul (half_pos ha).le (half_pos ha).le,
    add_halves]

end Rotations

end Sections
end Paper
end
