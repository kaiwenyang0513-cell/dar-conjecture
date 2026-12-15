module

public import Paper.WeightedPatch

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

/-! ## Trial classes and compactly supported exact perturbations -/

def exactTest (F : Field X I) (p : ℕ) (c : X → ℝ) (α : Total I) (x : X) :=
  gradeMap I p (probe F.e eps c α x)

structure Class (F : Field X I) (U : Set X) (p : ℕ) (S : Set (X → Total I)) : Prop where
  ne : S.Nonempty
  smooth : ∀ a ∈ S, ∀ x ∈ closure U, ContDiffAt ℝ ∞ a x
  grade : ∀ a ∈ S, ∀ x ∈ U, Grade p (a x)
  closed : ∀ a ∈ S, ∀ x ∈ U, F.ext a x = 0
  midpoint : ∀ a ∈ S, ∀ b ∈ S, (1/2:ℝ) • (a+b) ∈ S
  variation : ∀ a ∈ S, ∀ c : X → ℝ, ContDiff ℝ ∞ c → HasCompactSupport c →
    tsupport c ⊆ U → ∀ α t, a + (t:ℝ) • exactTest F p c α ∈ S

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [Nonempty I]
    [LinearOrder I] [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem scale_update (τ : X → ℝ) (a b : X → Total I) (t : ℝ) :
    rescale τ (a+t • b) = rescale τ a + t • rescale τ b := by
  funext x
  simp only [rescale,Pi.add_apply,Pi.smul_apply,smul_add,smul_comm (τ x) t]

omit [FiniteDimensional ℝ X] [Nonempty I] in
theorem Patch.trials (h : Patch F U M τ) (g : Class F U p S) :
    Trials (μ.restrict U) (rescale τ '' S) := by
  refine ⟨g.ne.image _,?_,?_⟩
  · rintro _ ⟨a,ha,rfl⟩
    exact h.mem (g.smooth a ha)
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
  refine ⟨_,g.midpoint a ha b hb,?_⟩
  funext x
  simp only [rescale,Pi.add_apply,Pi.smul_apply,smul_add,smul_comm (τ x) (1/2:ℝ)]

omit [FiniteDimensional ℝ X] [Nonempty I] [μ.IsAddHaarMeasure] in
theorem Patch.local_limit (h : Patch F U M τ) (ha : Small (μ.restrict U) (fun n => a - rescale τ (z n)))
    (K : Set X) (hk : IsCompact K) (hi : K ⊆ U) :
    Small (μ.restrict K) (fun n => recover τ a - z n) := by
  obtain ⟨_,hm,hb⟩ := h.inverse_bound (μ:=μ) hk hi
  have hh := ha.restrict K
  rw [Measure.restrict_restrict_of_subset hi] at hh
  refine (hh.multiply hm hb).congr fun n => ?_
  filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
  change (τ x)⁻¹ • (a x - rescale τ (z n) x) = (τ x)⁻¹ • a x - z n x
  rw [smul_sub]
  exact congrArg ((τ x)⁻¹ • a x - ·) (h.undo (z n) (hi hx))

omit [Nonempty I] in
theorem closed_grade (h : Patch F U M τ) (g : Class F U p S)
    (hm : Minimizes (μ.restrict U) M (rescale τ '' S) a) :
    F.Closed μ U (recover τ a) ∧ ∀ᵐ x ∂μ.restrict U, Grade p (recover τ a x) := by
  obtain ⟨u,hu,he⟩ := hm.limit
  choose z hz hz' using hu
  have ht : Small (μ.restrict U) (fun n => a - rescale τ (z n)) := by simpa only [hz'] using he
  have hf (n) (x) (hx : x ∈ U) := g.smooth _ (hz n) x (subset_closure hx)
  refine ⟨closed_limit (h.local_mem hm.finite) (h.local_limit ht) ?_ ?_,?_⟩
  · exact fun n K hk hi => square_on_compact hk (fun x hx =>
      (hf n x (hi hx)).continuousAt.continuousWithinAt)
  · exact fun n => smooth_closed F (hf n) (g.closed _ (hz n))
  have hd (n) : ∀ᵐ x ∂μ.restrict U, Grade p (rescale τ (z n) x) :=
    (ae_restrict_mem h.opened.measurableSet).mono fun x hx => grade_smul (g.grade _ (hz n) x hx) _
  exact (grade_limit ht hd).mono fun x hx => grade_smul hx _

end Minimum

end Bochner
end Paper
end
