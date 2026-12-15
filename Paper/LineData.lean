module

public import Paper.ResidualData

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
namespace Sweep
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {K L D : Set Y} {a b c d s t r T M : ℝ} {u v w x y z : Y}
    {P Z : ℕ → Set Y} {q : ℕ → Y} {τ : ℕ → ℝ}

open Compound
variable [Nontrivial Y] {J : Type*} [LinearOrder J] [Fintype J] (e : OrthonormalBasis J ℝ Y)
    {p : ℕ} {β : Y → Idx J p → ℝ}

variable [MeasurableSpace Y] [BorelSpace Y] {f : ℝ → ℝ≥0∞}

open Bochner Bochner.Field Bochner.Minimum Quadratic
variable {S U : Set Y} {φ : Y → ℝ} {w : Total J} {γ : ℕ → Y → Idx J p → ℝ}

open Blur
variable {n : ℕ} {δ : ℝ} {b₀ : Idx J p → ℝ}

variable {e} {k : ℕ → ℕ} {W : Y → ℝ≥0∞}

/-! ## One compactness argument for all points, directions and constant forms -/

structure Estimates (e : OrthonormalBasis J ℝ Y) (K L : Set Y) (T : ℝ)
    (β : Y → Idx J p → ℝ) (k : ℕ → ℕ) (W : Y → ℝ≥0∞) : Prop where
  solution : Solution e K L T β
  growing : StrictMono k
  measurable : Measurable W
  finite : (∫⁻ x, W x) ≠ ⊤
  regular : ∀ x ∈ region K L T, W x ≠ ⊤ → RegularAt e K L β x
  averages : ∀ x, W x ≠ ⊤ → AtPoint volume (data e K L T β) k x (W x).toReal

theorem Solution.estimates (h : Solution e K L T β) : ∃ k W, Estimates e K L T β k W := by
  obtain ⟨k,W,hk,hm,hf,he⟩ := Blur.selected h.data_mem
    ((ae_restrict_iff' h.tube.opened.measurableSet).mp h.regular)
  exact ⟨k,W,h,hk,hm,hf,fun x hx hw => (he x hw).1 hx,fun x hx => (he x hx).2⟩

namespace Estimates
variable (H : Estimates e K L T β k W)
include H

theorem margin (hx : x ∈ region K L T) :
    ∀ᶠ i in atTop, closedBall x (Blur.radius (k i)) ⊆ region K L T := by
  obtain ⟨r,hr,hi⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (H.solution.tube.opened.mem_nhds hx)
  filter_upwards [(Blur.shrink.comp H.growing.tendsto_atTop).eventually
    (gt_mem_nhds hr)] with i hi'
  exact (closedBall_subset_closedBall (le_of_lt hi')).trans hi

theorem smoothed_energy (b : Idx J p → ℝ) (hi : closedBall x (Blur.radius n) ⊆ region K L T) :
    energyMap b (mix volume n (data e K L T β) x) = mix volume n (errorEnergy e K L T β b) x := by
  refine through_local H.solution.data_mem _ ?_ hi
  filter_upwards [(ae_restrict_iff' H.solution.tube.opened.measurableSet).mp H.solution.regular]
    with y hy hu
  exact H.solution.data_energy _ hu (hy hu)

theorem smoothed_residual (b : Idx J p → ℝ) (hi : closedBall x (Blur.radius n) ⊆ region K L T) :
    differenceMap b (mix volume (fine n) (data e K L T β) x) =
      mix volume (fine n) (residual e K L T β b) x := by
  apply through_local H.solution.data_mem _
    (Eventually.of_forall (fun _ hy => data_difference e β b hy))
  rw [Blur.half]
  exact (closedBall_subset_closedBall (half_le_self (Blur.positive n).le)).trans hi

theorem endpoint (hx : x ∈ region K L T) (hw : W x ≠ ⊤) (b : Idx J p → ℝ) :
    Tendsto (fun i => mix volume (fine (k i)) (residual e K L T β b) x)
      atTop (𝓝 (residual e K L T β b x)) := by
  have ht := ((differenceMap b).continuous.tendsto _).comp (H.averages x hw).inner
  rw [data_difference e β b hx] at ht
  exact ht.congr' ((H.margin hx).mono fun _ hi => H.smoothed_residual b hi)

theorem energy_limit (hx : x ∈ region K L T) (hw : W x ≠ ⊤) (b : Idx J p → ℝ) :
    Tendsto (fun i => mix volume (k i) (errorEnergy e K L T β b) x)
      atTop (𝓝 (errorEnergy e K L T β b x)) := by
  have ht := ((energyMap b).continuous.tendsto _).comp (H.averages x hw).coarse
  rw [H.solution.data_energy b hx (H.regular x hx hw)] at ht
  exact ht.congr' ((H.margin hx).mono fun _ hi => H.smoothed_energy b hi)

end Estimates

end Sweep
end Paper
end
