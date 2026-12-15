module

public import Paper.JointBound

public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Quadratic

open WithLp
variable {X I : Type*} [MeasurableSpace X] {μ : Measure X} [Fintype I]
    {a b : ℕ → X → I → ℝ} {f g : X → I → ℝ} {C : ℝ} {φ : ℕ → ℕ}

/-! ## Weak subsequences and square integrable coefficient fields -/

theorem weak_subseq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {v : ℕ → H}
    (h : ∀ n, ‖v n‖ ≤ C) :
    ∃ w : H, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ y : H, Tendsto (fun i => ⟪v (φ i),y⟫) atTop (𝓝 ⟪w,y⟫) := by
  let d := InnerProductSpace.toDual ℝ H
  let u := fun n => StrongDual.toWeakDual (d (v n))
  obtain ⟨e,_,φ,hφ,he⟩ := WeakDual.isSeqCompact_closedBall ℝ H 0 C (x:=u) (by
    intro n
    change d (v n) ∈ Metric.closedBall 0 C
    rw [Metric.mem_closedBall,dist_zero_right,d.norm_map]; exact h n)
  obtain ⟨w,hw⟩ := d.surjective e.toStrongDual
  refine ⟨w,φ,hφ,fun y => ?_⟩
  have ht := ((WeakDual.eval_continuous y).tendsto e).comp he
  change Tendsto (fun i => d (v (φ i)) y) atTop (𝓝 (e.toStrongDual y)) at ht
  rw [← hw] at ht
  exact ht

def euclid (I : Type*) [Fintype I] : (I → ℝ) ≃L[ℝ] EuclideanSpace ℝ I :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).symm

theorem euclid_mem (h : MemLp f 2 μ) : MemLp (euclid I ∘ f) 2 μ :=
  h.of_le_mul ((euclid I).continuous.comp_aestronglyMeasurable h.aestronglyMeasurable)
    (Eventually.of_forall fun _ => (euclid I).toContinuousLinearMap.le_opNorm _)

def vector (f : X → I → ℝ) (h : MemLp f 2 μ) : Lp (EuclideanSpace ℝ I) 2 μ :=
  (euclid_mem h).toLp _

theorem vector_bound (hf : MemLp f 2 μ) (h : size μ f ≤ C) :
    ‖vector f hf‖ ≤ Real.sqrt (‖(euclid I).toContinuousLinearMap‖^2 * C) := by
  rw [vector,toLp_norm]
  apply Real.sqrt_le_sqrt
  exact (size_mono hf (C:=‖(euclid I).toContinuousLinearMap‖)
    (Eventually.of_forall fun _ => (euclid I).toContinuousLinearMap.le_opNorm _)).trans
      (mul_le_mul_of_nonneg_left h (sq_nonneg _))

theorem inner_vector (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪vector f hf,vector g hg⟫ = ∫ x, f x ⬝ᵥ g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(euclid_mem hf).coeFn_toLp,(euclid_mem hg).coeFn_toLp] with x hx hy
  rw [vector,vector,hx,hy,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct_comm]
  rfl

end Quadratic
end Paper
end
