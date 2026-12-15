module

public import Paper.CostSelection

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

/-! ## Bounded matrix fields tested against variable coefficients -/

structure BoundedMatrix (μ : Measure X) (M : X → Matrix I I ℝ) : Prop where
  meas : ∀ i j, Measurable fun x => M x i j
  bound : ∃ C : ℝ, ∀ᵐ x ∂μ, ∀ i j, ‖M x i j‖ ≤ C

def EntryLimit (μ : Measure X) (B : ℕ → X → Matrix I I ℝ) (M : X → Matrix I I ℝ) :=
  ∀ i j, ∀ ψ : X → ℝ, Integrable ψ μ →
    Tendsto (fun n => ∫ x, ψ x * B n x i j ∂μ) atTop (𝓝 (∫ x, ψ x * M x i j ∂μ))

theorem dot_mem (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => f x ⬝ᵥ g x) μ :=
  integrable_finsetSum _ fun i _ => (component hf i).integrable_mul (component hg i)

theorem Weak.restrict {S : Set X} (h : Weak μ a f) (hS : MeasurableSet S) :
    Weak (μ.restrict S) a f := by
  obtain ⟨C,hC⟩ := h.bounded
  refine ⟨h.measurable,h.limit.restrict _,fun n => (h.each n).restrict _,⟨C,fun n => ?_⟩,?_⟩
  · exact (setIntegral_le_integral (integrable (h.each n))
      (Eventually.of_forall fun _ => sq_nonneg _)).trans (hC n)
  intro g hg
  have he (v : X → I → ℝ) : (∫ x, v x ⬝ᵥ (S.indicator g x) ∂μ) = ∫ x in S, v x ⬝ᵥ g x ∂μ := by
    rw [← integral_indicator hS]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ S <;> simp [hx]
  simp_rw [← he]
  exact h.tests _ ((memLp_indicator_iff_restrict hS.nullMeasurableSet).mpr hg)

omit [MeasurableSpace X] in
theorem eval_sum (A : Matrix I I ℝ) (v : I → ℝ) :
    Compound.eval A v = ∑ i, ∑ j, v i * v j * A i j := by
  simp only [Compound.eval,dotProduct,mulVec,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem BoundedMatrix.entries (hm : BoundedMatrix μ M) (hg : MemLp g 2 μ) (i j : I) :
    Integrable (fun x => g x i * g x j * M x i j) μ := by
  obtain ⟨C,hC⟩ := hm.bound
  exact ((component hg i).integrable_mul (component hg j)).mul_bdd
    (hm.meas i j).aestronglyMeasurable (hC.mono fun _ h => h i j)

theorem BoundedMatrix.eval_mem (hm : BoundedMatrix μ M) (hg : MemLp g 2 μ) :
    Integrable (fun x => Compound.eval (M x) (g x)) μ := by
  simp only [eval_sum]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hm.entries hg i j

theorem BoundedMatrix.integral_eval (hm : BoundedMatrix μ M) (hg : MemLp g 2 μ) :
    (∫ x, Compound.eval (M x) (g x) ∂μ) =
      ∑ i, ∑ j, ∫ x, g x i * g x j * M x i j ∂μ := by
  simp only [eval_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hm.entries hg i j]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hm.entries hg i j

end Quadratic
end Paper
end
