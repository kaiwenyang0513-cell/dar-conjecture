module

public import Paper.ClosedTrials

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Bochner
open Compound
variable {I J : Type*} [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]
    {p : ℕ} {i j k : I} {A B C R : Matrix I I ℝ}

open DeRham
open scoped ContDiff
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Matrix.Norms.Operator MatrixOrder
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x v : X} {f g : X → Y} {u w : Y} {c : X → ℝ} {r : ℝ}

namespace Minimum
open MeasureTheory Quadratic Paper.Bochner.Field
variable [Nonempty I] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure] {K U : Set X} {F : Field X I} {τ : X → ℝ}
    {a b : X → Total I} {z : ℕ → X → Total I} {M : X → Op I} {S : Set (X → Total I)}

/-! ## The minimizing limit is weakly closed and weakly coclosed -/

omit [Nonempty I] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem Patch.transfer (h : Patch F U M τ) (a b : X → Total I) (hx : x ∈ U) :
    b x ⬝ᵥ F.dual x (recover τ a x) = rescale τ b x ⬝ᵥ M x (a x) := by
  rw [h.factor x hx,rescale,recover,_root_.smul_apply,map_smul,smul_smul,sq,
    mul_inv_cancel_right₀ (h.pos _ hx).ne',dotProduct_smul,smul_dotProduct]

omit [Nonempty I] [FiniteDimensional ℝ X] in
theorem first_variation (h : Patch F U M τ) (g : Class F U p S)
    (hm : Minimizes (μ.restrict U) M (rescale τ '' S) a)
    (hc : ContDiff ℝ ∞ c) (hk : HasCompactSupport c) (hi : tsupport c ⊆ U)
    (α : Total I) :
    ∫ x in U, rescale τ (exactTest F p c α) x ⬝ᵥ M x (a x) ∂μ = 0 := by
  have hh : ContDiff ℝ ∞ (exactTest F p c α) :=
    (gradeMap I p).contDiff.comp (probe_smooth _ _ hc _)
  refine hm.orthogonal h.uniform (h.trials g) (h.mem fun _ _ => hh.contDiffAt) ?_
  rintro _ ⟨b,hb,rfl⟩ t
  exact ⟨_,g.variation b hb c hc hk hi α t,scale_update _ _ _ _⟩

theorem harmonic (h : Patch F U M τ) (g : Class F U p S)
    (hm : Minimizes (μ.restrict U) M (rescale τ '' S) a) :
    F.WeakLocal μ U p (recover τ a) := by
  obtain ⟨he,hp⟩ := closed_grade h g hm
  have hi := h.local_mem hm.finite
  refine ⟨hi,hp,he,(coclosed_iff h.valid hi).mpr ?_⟩
  intro c hc hk hs α
  have ht := first_variation h g hm hc hk hs α
  have hu : ∀ x ∉ tsupport c, rescale τ (exactTest F p c α) x ⬝ᵥ M x (a x) = 0 := by
    intro x hx
    rw [rescale,exactTest,probe_off _ _ hx,map_zero,smul_zero,zero_dotProduct]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ:=μ.restrict U) hu,
    Measure.restrict_restrict_of_subset hs] at ht
  refine (integral_congr_ae ?_).trans ht
  have hp' := ae_mono (Measure.restrict_mono hs (le_refl μ)) hp
  filter_upwards [hp',ae_restrict_mem hk.measurableSet] with x hx hK
  rw [← h.transfer _ _ (hs hK),exactTest,dot_grade (dual_grade F x hx)]

theorem harmonic_minimum (μ : Measure X) [μ.IsAddHaarMeasure] (h : Patch F U M τ) (g : Class F U p S) :
    ∃ a, Minimizes (μ.restrict U) M (rescale τ '' S) a ∧ F.WeakLocal μ U p (recover τ a) := by
  obtain ⟨a,ha⟩ := minimize (μ:=μ.restrict U) h.uniform (h.trials g)
  exact ⟨a,ha,harmonic h g ha⟩

end Minimum

end Bochner
end Paper
end
