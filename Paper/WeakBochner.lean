module

public import Paper.LimitOperators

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

namespace Field
open Jet
variable {F : Field X I} {a b : X → Total I} {α β : Total I}

open MeasureTheory
variable [Nonempty I] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure] {S U : Set X} {d : X → ℝ}

open Quadratic Metric

/-! ## The localized Bochner inequality for weak harmonic forms -/

omit [FiniteDimensional ℝ X] [μ.IsAddHaarMeasure] in
theorem test_limit (hs : IsCompact S) (h : ∀ x ∈ S, F.Valid x)
    (hc : ContDiff ℝ ∞ c) (hd : ∀ x ∈ S, ContDiffAt ℝ ∞ d x) (p : ℕ)
    (ha : MemLp a 2 (μ.restrict S)) {b : ℕ → X → Total I}
    (hb : Small (μ.restrict S) (fun n => a - b n)) :
    Tendsto (fun n => ∫ x in S, F.testValue p c d (b n) x ∂μ) atTop
      (𝓝 (∫ x in S, F.testValue p c d a x ∂μ)) := by
  have hu : ContinuousOn (F.testOp p c d) S := fun x hx =>
    ((h x hx).testOp_smooth p hc.contDiffAt (hd x hx)).continuousAt.continuousWithinAt
  simp_rw [test_eq]
  exact pairing_limit hs hu ha hb

omit [FiniteDimensional ℝ X] [μ.IsAddHaarMeasure] in
theorem residual_limit (hs : IsCompact S) (h : ∀ x ∈ S, F.Valid x)
    (hc : ContDiff ℝ ∞ c) {b : ℕ → X → Total I} (hb : Small (μ.restrict S) b) :
    Tendsto (fun n => ∫ x in S, F.residual c (b n) x ∂μ) atTop (𝓝 0) := by
  have hu : ContinuousOn (F.residualOp c) S := fun x hx =>
    ((h x hx).residualOp_smooth hc.contDiffAt).continuousAt.continuousWithinAt
  have he : Small (μ.restrict S) (fun n => (0:X → Total I) - b n) := by
    refine ⟨fun n => MemLp.zero.sub (hb.1 n),?_⟩
    simpa only [zero_sub,size_negative] using hb.2
  simp_rw [residual_eq]
  simpa using! pairing_limit (a:=0) hs hu MemLp.zero he

theorem weak_bound (hs : IsCompact S) (hu : IsOpen U) (hi : S ⊆ U)
    (h : ∀ x ∈ U, F.Valid x) (hd : ∀ x ∈ S, ContDiffAt ℝ ∞ d x)
    (hb : ∀ x ∈ S, F.Barrier d x) (hc : ContDiff ℝ ∞ c) (ht : tsupport c ⊆ S)
    (ha : F.WeakLocal μ U p a) :
    (∫ x in S, F.testValue p c d a x ∂μ) ≤ 0 := by
  obtain ⟨K,hk,h₁,h₂⟩ := exists_compact_between hs hu hi
  obtain ⟨hm,hp,he,hq⟩ := ha.inside hk h₂
  let b := fun n => Blur.mix μ n (K.indicator a)
  have h' : ∀ x ∈ S, F.Valid x := fun x hx => h x (hi hx)
  have h₃ := hq.approximate hm (fun x hx => h x (h₂ (interior_subset hx))) hs isOpen_interior h₁
  have h₄ : Small (μ.restrict S) (fun n => a - b n) := by
    apply ((Blur.approximation hm).restrict S).congr
    intro n
    filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
    exact congrArg (· - b n x) (indicator_of_mem (interior_subset (h₁ hx)) a)
  have h₅ := test_limit hs h' hc hd p (ha.1 S hs hi) h₄
  refine le_of_tendsto_of_tendsto h₅ (residual_limit hs h' hc h₃) ?_
  filter_upwards [he.local_mix hm hs isOpen_interior h₁] with n hn
  exact integrated hs h' hd hb hc ht
    (fun _ _ => (Blur.mix_smooth (hm.locallyIntegrable (by norm_num)) n).contDiffAt)
    (fun x _ => mixed_grade hm hp n x) hn

end Field

end Bochner
end Paper
end
