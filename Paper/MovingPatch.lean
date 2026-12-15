module

public import Paper.DensityRatio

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
variable {u w : ℝ × X → ℝ} {P Q : ℝ × X → Op I} {s t C : ℝ}

/-! ## Joint estimates for the metric and the transport of the domain -/

structure Motion (K : Set X) (u w : ℝ × X → ℝ) (P Q : ℝ × X → Op I) : Prop where
  compact : IsCompact K
  direction : Outward K u w
  start : ∀ x, P (0,x) = Q (0,x)
  source : ∀ x ∈ K, ContDiffAt ℝ 1 P (0,x)
  target : ∀ x ∈ K, ContDiffAt ℝ 1 Q (0,x)

theorem Motion.bounds (H : Motion K u w P Q) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
      (∀ x ∈ K, ContDiffAt ℝ 1 u (s,x) ∧ ContDiffAt ℝ 1 w (s,x) ∧ ContDiffAt ℝ 1 Q (s,x)) ∧
      (∀ x ∈ K, 0 < w (s,x) → 0 < u (s,x)) ∧
      ∀ x ∈ K, 0 < u (s,x) → ‖P (s,x)‖ ≤ C ∧ ‖Q (s,x) - P (s,x)‖ ≤ C*s ∧
        Paper.Barrier.ratio ε u w s x ∈ Icc 0 (1+C*s) := by
  obtain ⟨A,hA,ha⟩ := H.direction.ratio_estimate H.compact he
  obtain ⟨B,hB,hb⟩ := cylinder_bound H.compact H.source
  obtain ⟨D,hD,hd⟩ := cylinder_bound H.compact H.target
  obtain ⟨_,_,hu⟩ := cylinder_bound H.compact H.direction.source
  obtain ⟨_,_,hw⟩ := cylinder_bound H.compact H.direction.target
  refine ⟨A+B+D,by positivity,?_⟩
  filter_upwards [ha,hb,hd,hu,hw,self_mem_nhdsWithin] with s hs ht hv ht' hv' hs'
  have hh : 0 ≤ s := le_of_lt hs'
  refine ⟨fun x hx => ⟨ht'.1 x hx,hv'.1 x hx,hv.1 x hx⟩,fun x hx => (hs x hx).1,?_⟩
  intro x hx h
  have hr := (hs x hx).2 h
  refine ⟨(ht.2.1 x hx).trans (by linarith),?_,hr.1,
    hr.2.trans (by linarith [mul_nonneg hB.le hh,mul_nonneg hD.le hh])⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Q (0,x)) _).trans ?_
  rw [norm_sub_rev (Q (0,x)) (P (s,x)),← H.start]
  have h₁ := hv.2.2 x hx
  rw [← H.start] at h₁
  linarith [ht.2.2 x hx,mul_nonneg hA.le hh]

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

theorem Motion.control (H : Motion K u w P Q) (he : 0 < ε) (μ : Measure X) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
      (∀ x ∈ K, 0 < w (s,x) → 0 < u (s,x)) ∧
      ∀ U : Set X, IsOpen U → U ⊆ K → (∀ x ∈ U, 0 < u (s,x)) →
        Controlled (μ.restrict U) (fun x => P (s,x)) (fun x => Q (s,x)) (Paper.Barrier.ratio ε u w s) s C := by
  obtain ⟨C,hC,hb⟩ := H.bounds he
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with s hs ht h₁
  refine ⟨hs.2.1,fun U ho hi hp => ⟨ht,le_of_lt h₁,hC,?_,?_,?_⟩⟩
  · have hc : ContinuousOn (fun x => Q (s,x)) U := fun x hx =>
      ((hs.1 x (hi hx)).2.2.continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    exact hc.aestronglyMeasurable ho.measurableSet
  · exact (ratio_cont he (fun x hx => (hs.1 x hx).1) (fun x hx => (hs.1 x hx).2.1)
      hi hp).aestronglyMeasurable ho.measurableSet
  exact (ae_restrict_mem ho.measurableSet).mono fun x hx => hs.2.2 x (hi hx) (hp x hx)

end Minimum

end Bochner
end Paper
end
