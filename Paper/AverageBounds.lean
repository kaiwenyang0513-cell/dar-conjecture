module

public import Paper.AveragedSupport
public import Paper.Zonotope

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

/-! ## Uniform approximation of supports with the degree-one error bound -/

theorem avg_bound (hd : Solid D) {M : ℝ} (hm : 0 ≤ M)
    (hM : ∀ u v, |ht D u - ht D v| ≤ ‖u-v‖*M) (n : ℕ) (x : X) :
    |avg b n (ht D) x - ht D x| ≤ mean b n displacement * M * ‖x‖ := by
  change |mean b n (sample D x) - ht D x| ≤ _
  rw [← mean_const b n (ht D x),← mean_mul,← mean_mul]
  refine mean_abs b n (sample_cont hd _) continuous_const
    ((displacement_cont.mul continuous_const).mul continuous_const) ?_
  intro g
  apply (hM (act g⁻¹ x) x).trans
  rw [mul_right_comm (displacement g) M]
  exact mul_le_mul_of_nonneg_right (displacement_bound g x) hm

def radius (n : ℕ) : ℝ := 1/(n+1:ℝ)

theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

def regularAverage (D : Set X) (n : ℕ) (δ : ℝ) :=
  δ • ballRef X + window (avg b n (ht D))

theorem regular_rep (hd : Solid D) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Represents (regularAverage b D n δ) (fun w => δ * ‖w‖ + avg b n (ht D) w) := by
  simpa only [regularAverage,ball_height] using
    ((represents_solid (ball_window (X:=X)).toSolid).scale (hδ).le).sum (avg_rep b hd n)

theorem regular_solid (hd : Solid D) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) : Solid (regularAverage b D n δ) := by
  have hr := regular_rep b hd n hδ
  obtain ⟨z,hz⟩ := (avg_rep b hd n).ne
  exact ⟨hr.compact,hr.convex,⟨_,interior_sum (ball_window.smul (hδ)).zero hz⟩⟩

theorem regular_smooth (hd : Solid D) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    SmoothBody (regularAverage b D n δ) := by
  have hh := avg_rep b hd n
  refine ⟨⟨regular_solid b hd n hδ,⟨_,hδ,_,hh.compact,hh.convex,hh.ne,rfl⟩⟩,?_⟩
  intro u hu
  rw [(regular_rep b hd n hδ).height]
  exact (contDiffAt_const.mul (contDiffAt_id.norm ℝ hu)).add
    (avg_smooth b (fun _ h => hd.hom h) hd.continuous hu n)

def roundedAverage (D : Set X) (n : ℕ) := regularAverage b D n (radius n)

theorem round_rep (hd : Solid D) (n : ℕ) :
    Represents (roundedAverage b D n) (fun w => radius n * ‖w‖ + avg b n (ht D) w) :=
  regular_rep b hd n (radius_pos n)

theorem round_solid (hd : Solid D) (n : ℕ) : Solid (roundedAverage b D n) :=
  regular_solid b hd n (radius_pos n)

theorem round_smooth (hd : Solid D) (n : ℕ) : SmoothBody (roundedAverage b D n) :=
  regular_smooth b hd n (radius_pos n)

end Rotations

end Sections
end Paper
end
