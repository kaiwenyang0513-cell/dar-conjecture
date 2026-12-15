module

public import Paper.RegularEnergy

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
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Matrix.Norms.Operator MatrixOrder
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x v : X} {f g : X → Y} {u w : Y} {c : X → ℝ} {r : ℝ}

namespace Minimum
open MeasureTheory Quadratic Paper.Bochner.Field Paper.Barrier
variable {K U : Set X} {F : Field X I} {τ h d : X → ℝ} {ε : ℝ}
    {a b : X → Total I} {M : X → Op I} {S : Set (X → Total I)}

variable {s t r σ : ℝ} {A : Set ℝ}

open Shift
namespace Family
variable {G : Family X I} {V : X → X} {E : X ≃ₜ X} {l : Basis I ℝ X}
    [FiniteDimensional ℝ X]
variable {δ : ℝ}
variable {P : Periods X p} {b₀ : ℝ}
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]

/-! ## Lower comparison by restriction to the original domain -/

omit [MeasurableSpace X] [BorelSpace X] in
theorem expand_subset (G : Family X I) (l : Basis I ℝ X) (P : Periods X p)
    (t : ℝ) (hs : 0 ≤ s) : G.domain t ⊆ (G.expand l P s).domain t :=
  fun _ hx => add_pos_of_pos_of_nonneg hx hs

omit [MeasurableSpace X] [BorelSpace X] in
theorem trials_restrict (hs : 0 ≤ s) (ha : a ∈ (G.expand l P s).forms t) :
    a ∈ P.trials l (G.domain t) := by
  obtain ⟨α,hα,rfl⟩ := ha
  change P.represents ((G.expand l P s).domain t) α at hα
  exact ⟨α,⟨fun x hx => hα.1 _ (G.expand_subset l P t hs hx),hα.2⟩,rfl⟩

omit [MeasurableSpace X] [BorelSpace X] in
theorem trials_continuous (ha : a ∈ P.trials l U) : Continuous a := by
  obtain ⟨α,_,rfl⟩ := ha
  exact (encode_smooth l α).continuous

theorem restriction_bound (H : G.Band A K b₀) (ht : t ∈ A) (hs : s ∈ Icc 0 b₀)
    (he : 0 < ε) (ha : a ∈ (G.expand l P s).forms t) (μ : Measure X) [μ.IsAddHaarMeasure] :
    Paper.Barrier.density ε s * G.raw l P μ t ≤
      ∫ x in (G.expand l P s).domain t, (G.expand l P s).weighted ε t a x ∂μ := by
  have hg := H.corridor ht
  have hf := H.expanded ht hs l P
  have hc := trials_continuous (trials_restrict hs.1 ha)
  have ho := hg.defining.opened
  have h₁ := hg.integrable hc μ
  have h₂ := hf.weighted_integrable hc ε μ
  have hi := G.expand_subset l P t hs.1
  have hh : G.raw l P μ t ≤ ∫ x in G.domain t, base (fun y => G.matrix (t,y)) a x ∂μ :=
    hg.least (trials_restrict hs.1 ha)
  refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans ?_
  rw [← integral_const_mul]
  refine (setIntegral_mono_on (h₁.const_mul _) (h₂.mono_set hi) ho.measurableSet ?_).trans
    (setIntegral_mono_set h₂ (hf.nonnegative _) (Eventually.of_forall fun _ hx => hi hx))
  intro x hx
  rw [weighted_eq]
  exact mul_le_mul_of_nonneg_right
    (density_mono he (le_add_of_nonneg_left (show 0 ≤ G.depth (t,x) from le_of_lt hx)))
    (base_pos (M:=fun y => G.matrix (t,y)) (x:=x)
      (hg.regular.positive _ (hg.covers (subset_closure hx))) a)

theorem expanded_lower (H : G.Band A K b₀) (ht : t ∈ A) (hs : s ∈ Icc 0 b₀)
    (he : 0 < ε) (hne : ∃ α, P.represents ((G.expand l P s).domain t) α)
    (μ : Measure X) [μ.IsAddHaarMeasure] :
    Paper.Barrier.density ε s * G.raw l P μ t ≤ (G.expand l P s).minimum μ ε t := by
  obtain ⟨α,hα⟩ := hne
  let F := G.expand l P s
  have hi : (F.forms t).Nonempty := ⟨_,α,hα,rfl⟩
  refine le_csInf ((hi.image (rescale (F.scalar ε t))).image _) ?_
  rintro _ ⟨_,⟨a,ha,rfl⟩,rfl⟩
  exact restriction_bound H ht hs he ha μ

end Family

end Minimum

end Bochner
end Paper
end
