module

public import Paper.CostVariation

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
open MeasureTheory Quadratic Paper.Bochner.Field Paper.Barrier
variable {K U : Set X} {F : Field X I} {τ h d : X → ℝ} {ε : ℝ}
    {a b : X → Total I} {M : X → Op I} {S : Set (X → Total I)}
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    {q : X → ℝ} {R : X → Op I}

/-! ## Integrability of the singular first variation near the boundary -/

omit [NormedSpace ℝ X] in
theorem compact_factor (hu : IsOpen U) (hk : IsCompact (closure U))
    (hc : ContinuousOn c (closure U)) (hd : IntegrableOn d U μ) :
    IntegrableOn (fun x => c x * d x) U μ := by
  obtain ⟨_,hb⟩ := hk.exists_bound_of_continuousOn hc
  exact Integrable.bdd_mul hd ((hc.mono subset_closure).aestronglyMeasurable hu.measurableSet)
    ((ae_restrict_mem hu.measurableSet).mono fun x hx => hb x (subset_closure hx))

omit [NormedSpace ℝ X] in
theorem compact_base (hu : IsOpen U) (hk : IsCompact (closure U))
    (hr : ContinuousOn R (closure U)) (ha : MemLp a 2 (μ.restrict U)) :
    IntegrableOn (base R a) U μ := by
  obtain ⟨_,hb⟩ := hk.exists_bound_of_continuousOn hr
  exact moved_integrable ((hr.mono subset_closure).aestronglyMeasurable hu.measurableSet)
    ((ae_restrict_mem hu.measurableSet).mono fun x hx => hb x (subset_closure hx)) ha

theorem cost_integrable (H : Defining U h) (hq : ContinuousOn q (closure U))
    (hr : ContinuousOn R (closure U)) (ha : MemLp a 2 (μ.restrict U))
    (hm : IntegrableOn (moment ε h M a) U μ) :
    IntegrableOn (costRate ε h M a q R) U μ :=
  (compact_base H.opened H.compact hr ha).add (compact_factor H.opened H.compact hq hm)

theorem finite_moment (H : Defining U h) (hM : ContinuousOn M (closure U))
    (hq : ContinuousOn q (closure U)) (hs : ∀ x ∈ closure U, h x = 0 → q x ≠ 0)
    (hr : ContinuousOn R (closure U)) (ha : MemLp a 2 (μ.restrict U))
    (hv : IntegrableOn (costRate ε h M a q R) U μ) :
    IntegrableOn (moment ε h M a) U μ := by
  have hc : ContinuousOn h (closure U) :=
    fun x hx => (H.regular x hx).continuousAt.continuousWithinAt
  let b := fun x => h x ^ 4 + q x ^ 2
  have hb (x : X) (hx : x ∈ closure U) : b x ≠ 0 := by
    by_cases hn : h x = 0
    · exact (add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_ne_zero (hs x hx hn))).ne'
    exact (add_pos_of_pos_of_nonneg (by positivity) (by positivity)).ne'
  have he : ContinuousOn (fun x => (b x)⁻¹) (closure U) :=
    ((hc.pow 4).add (hq.pow 2)).inv₀ hb
  have h₁ := compact_factor H.opened H.compact
    ((continuousOn_const (c:=2*ε)).mul (hc.pow 2)) (compact_base H.opened H.compact hM ha)
  have h₂ := compact_factor H.opened H.compact hq
    (hv.sub (compact_base H.opened H.compact hr ha))
  refine (compact_factor H.opened H.compact he (h₁.add h₂)).congr_fun ?_ H.opened.measurableSet
  intro x hx
  have hh := (H.pos x hx).ne'
  have ht := hb x (subset_closure hx)
  simp only [Pi.add_apply,Pi.sub_apply,costRate,moment,Paper.Barrier.slope,add_sub_cancel_left]
  rw [inv_mul_eq_div,div_eq_iff ht,Pi.mul_apply,Pi.pow_apply]
  unfold b
  field_simp

end Minimum

end Bochner
end Paper
end
