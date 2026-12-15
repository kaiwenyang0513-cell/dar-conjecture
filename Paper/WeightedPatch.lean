module

public import Paper.GradeProjection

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

/-! ## Factoring the vanishing scalar weight from the uniformly positive metric -/

structure Patch (F : Field X I) (U : Set X) (M : X → Op I) (τ : X → ℝ) : Prop where
  opened : IsOpen U
  compact : IsCompact (closure U)
  metric : ContinuousOn M (closure U)
  positive : ∀ x ∈ closure U, ∀ z : Total I, z ≠ 0 → 0 < z ⬝ᵥ M x z
  scalar : ContinuousOn τ (closure U)
  pos : ∀ x ∈ U, 0 < τ x
  valid : ∀ x ∈ U, F.Valid x
  factor : ∀ x ∈ U, F.dual x = τ x ^ 2 • M x

def rescale (τ : X → ℝ) (a : X → Total I) (x : X) := τ x • a x
def recover (τ : X → ℝ) (b : X → Total I) (x : X) := (τ x)⁻¹ • b x

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [Nonempty I] in
theorem Patch.undo (h : Patch F U M τ) (a : X → Total I) {x : X} (hx : x ∈ U) :
    recover τ (rescale τ a) x = a x := inv_smul_smul₀ (h.pos _ hx).ne' _

omit [FiniteDimensional ℝ X] [Nonempty I] [μ.IsAddHaarMeasure] in
theorem Patch.uniform (h : Patch F U M τ) : Uniform (μ.restrict U) M := by
  obtain ⟨C,hC⟩ := h.compact.exists_bound_of_continuousOn h.metric
  obtain ⟨c,hc,hc'⟩ := coercive h.compact h.metric h.positive
  have he := ae_restrict_mem (μ:=μ) h.opened.measurableSet
  refine ⟨(h.metric.mono subset_closure).aestronglyMeasurable h.opened.measurableSet,
    ⟨C,he.mono fun _ hx => hC _ (subset_closure hx)⟩,?_,
    c,hc,he.mono fun _ hx => hc' _ (subset_closure hx)⟩
  filter_upwards [he] with x hx a b
  have hh : a ⬝ᵥ F.dual x b = b ⬝ᵥ F.dual x a := by
    rw [dual_pair,dual_pair,metric_symm (B:=F.co x) (F.jet x).symm]
  rw [h.factor x hx,_root_.smul_apply,_root_.smul_apply,dotProduct_smul,dotProduct_smul,
    smul_eq_mul,smul_eq_mul] at hh
  exact mul_left_cancel₀ (sq_pos_of_pos (h.pos x hx)).ne' hh

omit [FiniteDimensional ℝ X] [Nonempty I] in
theorem Patch.mem (h : Patch F U M τ) (ha : ∀ x ∈ closure U, ContDiffAt ℝ ∞ a x) :
    MemLp (rescale τ a) 2 (μ.restrict U) :=
  (square_on_compact (μ:=μ) (a:=rescale τ a) h.compact
    (h.scalar.smul (fun x hx => (ha x hx).continuousAt.continuousWithinAt))).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)

omit [FiniteDimensional ℝ X] [Nonempty I] [μ.IsAddHaarMeasure] in
theorem Patch.inverse_bound (h : Patch F U M τ) (hk : IsCompact K) (hi : K ⊆ U) :
    ∃ C : ℝ, AEStronglyMeasurable (fun x => (τ x)⁻¹ • (1:Op I)) (μ.restrict K) ∧
      ∀ᵐ x ∂μ.restrict K, ‖(τ x)⁻¹ • (1:Op I)‖ ≤ C := by
  have hh : ContinuousOn (fun x => (τ x)⁻¹ • (1:Op I)) K :=
    ((h.scalar.mono (hi.trans subset_closure)).inv₀ fun x hx =>
      (h.pos x (hi hx)).ne').smul continuousOn_const
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hh
  exact ⟨C,hh.aestronglyMeasurable hk.measurableSet,(ae_restrict_mem hk.measurableSet).mono hC⟩

omit [FiniteDimensional ℝ X] [Nonempty I] [μ.IsAddHaarMeasure] in
theorem Patch.local_mem (h : Patch F U M τ) (ha : MemLp a 2 (μ.restrict U))
    (K : Set X) (hk : IsCompact K) (hi : K ⊆ U) :
    MemLp (recover τ a) 2 (μ.restrict K) := by
  obtain ⟨_,hh,hb⟩ := h.inverse_bound (μ:=μ) hk hi
  exact multiply (ha.mono_measure (Measure.restrict_mono hi le_rfl)) hh hb

end Minimum

end Bochner
end Paper
end
