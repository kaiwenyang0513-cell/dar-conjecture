module

public import Paper.Quantile

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Triangle
open Cells
open Real Scalar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S F G : Set E} {f g h : E → ℝ} {x y : E} {u v t r a b c : ℝ} {k : ℕ}

/-! ## Diagonal data and the substitution property

A transport between equal masses records the target and each positive
diagonal derivative. Two transports are constructed in a common order,
which permits substitution for all their positive linear combinations. -/

structure Plan (S F : Set E) (f g : E → ℝ) (k : ℕ) where
  toFun : E → E
  diag : E → Fin k → ℝ
  into : MapsTo toFun S F
  cont : ∀ x ∈ S, ContinuousAt toFun x
  dcont : ∀ x ∈ S, ContinuousAt diag x
  pos : ∀ x ∈ S, ∀ i, 0 < diag x i
  change : ∀ x ∈ S, g (toFun x) * (∏ i, diag x i) = f x

variable (Y : Plan S F f g k) (Z : Plan S G f h k)

def mix (a b c : ℝ) (x : E) :=
  a • x + b • Y.toFun x + c • Z.toFun x

def jac (a b c : ℝ) (x : E) :=
  ∏ i, (a+b*Y.diag x i+c*Z.diag x i)

theorem mix_cont (a b c : ℝ) : ContinuousOn (mix Y Z a b c) S := by
  intro x hx
  exact (((continuousAt_id.const_smul a).add ((Y.cont x hx).const_smul b)).add
    ((Z.cont x hx).const_smul c)).continuousWithinAt

omit [NormedSpace ℝ E] in
theorem jac_cont (a b c : ℝ) : ContinuousOn (jac Y Z a b c) S := by
  intro x hx
  have hy := Y.dcont x hx
  have hz := Z.dcont x hx
  apply ContinuousAt.continuousWithinAt
  exact tendsto_finsetProd _ fun i _ => (tendsto_const_nhds.add (tendsto_const_nhds.mul
    (continuousAt_pi.mp hy i).tendsto)).add (tendsto_const_nhds.mul (continuousAt_pi.mp hz i).tendsto)

omit [NormedSpace ℝ E] in
theorem jac_nonneg (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hx : x ∈ S) :
    0 ≤ jac Y Z a b c x :=
  Finset.prod_nonneg fun i _ => add_nonneg
    (add_nonneg ha (mul_nonneg hb (Y.pos _ hx i).le)) (mul_nonneg hc (Z.pos _ hx i).le)

variable [MeasurableSpace E]

def Substitute (μ : Measure E) : Prop :=
  ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 < a+b+c →
    ∀ H : E → ℝ≥0∞, Measurable H →
      (∫⁻ x in S, ENNReal.ofReal (jac Y Z a b c x) * H (mix Y Z a b c x) ∂μ) ≤
        ∫⁻ u, H u ∂μ

def Couplings (μ : Measure E) (k : ℕ) :=
  ∀ ⦃S F G : Set E⦄ ⦃f g h : E → ℝ⦄,
    Patch S f → Patch F g → Patch G h →
    (∫ x in S, f x ∂μ) = (∫ x in F, g x ∂μ) →
    (∫ x in S, f x ∂μ) = (∫ x in G, h x ∂μ) →
    ∃ (Y : Plan S F f g k) (Z : Plan S G f h k), Substitute Y Z μ

end Triangle
end Paper
end
