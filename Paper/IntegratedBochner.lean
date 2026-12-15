module

public import Paper.CompactFlux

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

namespace Field
open Jet
variable {F : Field X I} {a b : X → Total I} {α β : Total I}

open MeasureTheory
variable [Nonempty I] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure] {S U : Set X} {d : X → ℝ}

/-! ## Integrated Bochner estimate on interior patches -/

def testValue (F : Field X I) (p : ℕ) (c d : X → ℝ) (a : X → Total I) (x : X) :=
  F.weight x * ((p:ℝ)*c x^2*F.rateEnergy a d x -
    2*eval (F.co x) (F.gradient c x)*F.energy a x)

def residual (F : Field X I) (c : X → ℝ) (a : X → Total I) (x : X) :=
  F.weight x * (2*c x^2*F.energy a x)

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem Valid.test_smooth (h : F.Valid x) (hc : ContDiffAt ℝ ∞ c x)
    (hd : ContDiffAt ℝ ∞ d x) (ha : ContDiffAt ℝ ∞ a x) :
    ContDiffAt ℝ ∞ (F.testValue p c d a) x :=
  h.logarithm.mul (((contDiffAt_const.mul (hc.pow 2)).mul (h.smooth_rate ha hd)).sub
    ((contDiffAt_const.mul (h.smooth_cut hc)).mul (h.metric_smooth ha ha)))

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem Valid.residual_smooth (h : F.Valid x) (hc : ContDiffAt ℝ ∞ c x)
    (ha : ContDiffAt ℝ ∞ a x) : ContDiffAt ℝ ∞ (F.residual c a) x :=
  h.logarithm.mul ((contDiffAt_const.mul (hc.pow 2)).mul (h.metric_smooth ha ha))

theorem integrated (hs : IsCompact S) (h : ∀ x ∈ S, F.Valid x)
    (hd : ∀ x ∈ S, ContDiffAt ℝ ∞ d x) (hb : ∀ x ∈ S, F.Barrier d x)
    (hc : ContDiff ℝ ∞ c) (hi : tsupport c ⊆ S)
    (ha : ∀ x ∈ S, ContDiffAt ℝ ∞ a x)
    (hp : ∀ x ∈ S, Grade p (a x)) (he : ∀ x ∈ S, F.ext a =ᶠ[𝓝 x] 0) :
    (∫ x in S, F.testValue p c d a x ∂μ) ≤
      ∫ x in S, F.residual c (F.trace a) x ∂μ := by
  let q := fun x i => c x^2 * F.flux a x i
  have hq (i) : ContDiff ℝ ∞ (fun x => q x i) := square_smooth hc _
    (fun x hx => (h x (hi hx)).flux_smooth (ha x (hi hx)) i)
  have hu (i) : tsupport (fun x => q x i) ⊆ S := (square_sub c _).trans hi
  obtain ⟨hg,hz⟩ := F.divergence_zero (μ:=μ) hs hq hu
  have ht : IntegrableOn (F.testValue p c d a) S μ :=
    ContinuousOn.integrableOn_compact hs fun x hx =>
      ((h x hx).test_smooth hc.contDiffAt (hd x hx) (ha x hx)).continuousAt.continuousWithinAt
  have hr : IntegrableOn (F.residual c (F.trace a)) S μ :=
    ContinuousOn.integrableOn_compact hs fun x hx =>
      ((h x hx).residual_smooth hc.contDiffAt
        ((h x hx).trace_smooth (ha x hx))).continuousAt.continuousWithinAt
  calc
    _ ≤ ∫ x in S, F.divergence q x + F.residual c (F.trace a) x ∂μ := by
      refine setIntegral_mono_on ht (hg.add hr) hs.measurableSet ?_
      intro x hx
      have hh := local_estimate (h x hx) (ha x hx) (hp x hx) (he x hx) hc.contDiffAt (hb x hx)
      unfold testValue q residual
      linarith
    _ = _ := by rw [integral_add hg hr,hz,zero_add]

end Field

end Bochner
end Paper
end
