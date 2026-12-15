module

public import Paper.IntegratedBochner
public import Paper.SmoothTests

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Quadratic
open scoped ContDiff
variable {X Y Z : Type*} [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    [MeasurableSpace X] {μ : Measure X} {f g : X → Y} {a : ℕ → X → Y} {b : ℕ → X → Z}

/-! ## Mean square estimates in local coordinates -/

def size (μ : Measure X) (f : X → Y) := ∫ x, ‖f x‖^2 ∂μ

def Small (μ : Measure X) (a : ℕ → X → Y) : Prop :=
  (∀ n, MemLp (a n) 2 μ) ∧ Tendsto (fun n => size μ (a n)) atTop (𝓝 0)

theorem pos (μ : Measure X) (f : X → Y) : 0 ≤ size μ f :=
  integral_nonneg fun _ => sq_nonneg _

theorem integrable (hf : MemLp f 2 μ) : Integrable (fun x => ‖f x‖^2) μ :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

theorem size_le {g : X → ℝ} (h : Integrable g μ)
    (hb : ∀ᵐ x ∂μ, ‖f x‖ ^ 2 ≤ g x) : size μ f ≤ ∫ x, g x ∂μ :=
  integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) h hb

theorem size_mono {g : X → Z} {C : ℝ} (h : MemLp g 2 μ)
    (hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ C * ‖g x‖) : size μ f ≤ C^2 * size μ g := by
  unfold size
  rw [← integral_const_mul]
  refine size_le ((integrable h).const_mul _) ?_
  filter_upwards [hb] with x hx
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hx _

theorem size_add (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    size μ (f+g) ≤ 2 * (size μ f + size μ g) := by
  unfold size
  rw [← integral_add (integrable hf) (integrable hg),← integral_const_mul]
  apply size_le (((integrable hf).add (integrable hg)).const_mul _)
  filter_upwards with x
  rw [Pi.add_apply]
  dsimp only [Pi.add_apply]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _).trans
    (by nlinarith [sq_nonneg (‖f x‖-‖g x‖)])

theorem size_negative (μ : Measure X) (f : X → Y) : size μ (-f) = size μ f := by
  simp [size]

theorem size_sub (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    size μ (f-g) ≤ 2 * (size μ f + size μ g) := by
  simpa only [sub_eq_add_neg,size_negative] using size_add hf hg.neg

theorem Small.add (ha : Small μ a) {b : ℕ → X → Y} (hb : Small μ b) :
    Small μ (a+b) := by
  refine ⟨fun n => (ha.1 n).add (hb.1 n),?_⟩
  have hu := (ha.2.add hb.2).const_mul 2
  rw [add_zero,mul_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun n => pos _ _) (fun n => size_add (ha.1 n) (hb.1 n))

theorem Small.sub (ha : Small μ a) {b : ℕ → X → Y} (hb : Small μ b) :
    Small μ (a-b) := by
  refine ⟨fun n => (ha.1 n).sub (hb.1 n),?_⟩
  have hu := (ha.2.add hb.2).const_mul 2
  rw [add_zero,mul_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun n => pos _ _) (fun n => size_sub (ha.1 n) (hb.1 n))

theorem Small.sum {I : Type*} [Fintype I] {f : I → ℕ → X → Y} (h : ∀ i, Small μ (f i)) :
    Small μ (fun n x => ∑ i, f i n x) := by
  classical
  suffices ∀ s : Finset I, Small μ (∑ i ∈ s, f i) by
    rw [show (fun n x => ∑ i, f i n x) = ∑ i, f i by ext; simp [Finset.sum_apply]]
    exact this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [Small,size,MemLp.zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i).add ih

end Quadratic
end Paper
end
