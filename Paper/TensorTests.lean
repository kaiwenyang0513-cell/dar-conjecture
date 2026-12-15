module

public import Paper.SmoothClosed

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

open Compound Matrix
variable {M : X → Matrix I I ℝ} {B : ℕ → X → Matrix I I ℝ}

/-! ## Testing a column of the transposed compound matrix -/

variable [IsFiniteMeasure μ]

theorem BoundedMatrix.pull_mem (h : BoundedMatrix μ M) (v : I → ℝ) :
    MemLp (fun x => (M x)ᵀ *ᵥ v) 2 μ := by
  obtain ⟨C,hC⟩ := h.bound
  have hm : Measurable fun x => (M x)ᵀ *ᵥ v := by
    apply Measurable.of_eval
    intro i
    exact Finset.measurable_fun_sum Finset.univ fun j _ => (h.meas j i).mul_const _
  refine MemLp.of_bound hm.aestronglyMeasurable (∑ j, |C| * ‖v j‖) ?_
  filter_upwards [hC] with x hx
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hx j i).trans (le_abs_self _)) (norm_nonneg _))

theorem BoundedMatrix.integral_pull (hm : BoundedMatrix μ M)
    (v : I → ℝ) (hg : MemLp g 2 μ) :
    (∫ x, ((M x)ᵀ *ᵥ v) ⬝ᵥ g x ∂μ) =
      ∑ i, ∑ j, ∫ x, (v j * g x i) * M x j i ∂μ := by
  obtain ⟨C,hC⟩ := hm.bound
  have hi (i j : I) : Integrable (fun x => v j * g x i * M x j i) μ :=
    (((component hg i).integrable (by norm_num)).const_mul _).mul_bdd
      (hm.meas j i).aestronglyMeasurable (hC.mono fun _ h => h j i)
  have he (x) : ((M x)ᵀ *ᵥ v) ⬝ᵥ g x = ∑ i, ∑ j, (v j * g x i) * M x j i := by
    simp only [dotProduct,mulVec,Finset.sum_mul,transpose_apply]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [he]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hi i j

theorem EntryLimit.pull (h : EntryLimit μ B M) (hm : BoundedMatrix μ M)
    (hb : ∀ᶠ n in atTop, BoundedMatrix μ (B n)) (v : I → ℝ) (hg : MemLp g 2 μ) :
    Tendsto (fun n => ∫ x, ((B n x)ᵀ *ᵥ v) ⬝ᵥ g x ∂μ)
      atTop (𝓝 (∫ x, ((M x)ᵀ *ᵥ v) ⬝ᵥ g x ∂μ)) := by
  rw [hm.integral_pull v hg]
  have hu := tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ =>
    h j i (fun x => v j * g x i) (((component hg i).integrable (by norm_num)).const_mul _)
  exact hu.congr' (hb.mono fun _ hn => (hn.integral_pull v hg).symm)

end Quadratic
end Paper
end
