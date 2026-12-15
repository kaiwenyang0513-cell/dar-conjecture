module

public import Paper.MatrixTesting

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

/-! ## Lower semicontinuity by testing the defining supremum -/

theorem EntryLimit.eval (h : EntryLimit μ B M) (hm : BoundedMatrix μ M)
    (hb : ∀ᶠ n in atTop, BoundedMatrix μ (B n)) (hg : MemLp g 2 μ) :
    Tendsto (fun n => ∫ x, Compound.eval (B n x) (g x) ∂μ)
      atTop (𝓝 (∫ x, Compound.eval (M x) (g x) ∂μ)) := by
  rw [hm.integral_eval hg]
  have hu := tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ =>
    h i j (fun x => g x i * g x j) ((component hg i).integrable_mul (component hg j))
  exact hu.congr' (hb.mono fun _ hn => (hn.integral_eval hg).symm)

theorem BoundedMatrix.payoff_mem (hm : BoundedMatrix μ M) (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) : Integrable (fun x => payoff (M x) (f x) (g x)) μ :=
  ((dot_mem hf hg).const_mul 2).sub (hm.eval_mem hg)

theorem BoundedMatrix.payoff_integral (hm : BoundedMatrix μ M) (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) :
    (∫ x, payoff (M x) (f x) (g x) ∂μ) =
      2 * (∫ x, f x ⬝ᵥ g x ∂μ) - ∫ x, Compound.eval (M x) (g x) ∂μ := by
  unfold payoff
  rw [integral_sub ((dot_mem hf hg).const_mul 2) (hm.eval_mem hg),integral_const_mul]

theorem dual_bound (hm : BoundedMatrix μ M) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ENNReal.ofReal (∫ x, payoff (M x) (f x) (g x) ∂μ) ≤ ∫⁻ x, cost (M x) (f x) ∂μ := by
  have hi := hm.payoff_mem hf hg
  refine (ENNReal.ofReal_le_ofReal (integral_mono hi hi.pos_part
    (fun _ => le_max_left _ _))).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hi.pos_part (Eventually.of_forall fun _ => le_max_right _ _)]
  apply lintegral_mono
  intro x
  simp only [ENNReal.ofReal_max,ENNReal.ofReal_zero,max_eq_left (show (0:ℝ≥0∞) ≤ _ from bot_le)]
  exact payoff_le _ _ _

theorem lower_cost [IsFiniteMeasure μ] (ha : Weak μ a f) (h : EntryLimit μ B M)
    (hm : BoundedMatrix μ M) (hb : ∀ᶠ n in atTop, BoundedMatrix μ (B n)) :
    (∫⁻ x, cost (M x) (f x) ∂μ) ≤
      liminf (fun n => ∫⁻ x, cost (B n x) (a n x) ∂μ) atTop := by
  apply integrated_cost hm.meas ha.measurable
  intro g hg
  refine ⟨hm.payoff_mem ha.limit hg,?_⟩
  rw [hm.payoff_integral ha.limit hg]
  have ht := ENNReal.tendsto_ofReal (((ha.tests g hg).const_mul 2).sub (h.eval hm hb hg))
  rw [← ht.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [hb] with n hn
  rw [← hn.payoff_integral (ha.each n) hg]
  exact dual_bound hn (ha.each n) hg

end Quadratic
end Paper
end
