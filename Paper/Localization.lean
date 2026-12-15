module

public import Paper.BochnerDivergence
public import Paper.DifferentialMinor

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

/-! ## The Bochner inequality on a relatively compact test region -/

def Barrier (F : Field X I) (f : X → ℝ) (x : X) : Prop :=
  ∃ (C : Matrix I I ℝ) (n : I → ℝ) (s t r : ℝ), C.PosSemidef ∧ s ≤ 0 ∧ t ≤ 0 ∧ f x = s*r ∧
    F.covarVector x = s • (F.co x*C - r • (1:Matrix I I ℝ)) + t • vecMulVec (F.co x *ᵥ n) n

variable {d : X → ℝ} {S : Set X}

theorem local_estimate (h : F.Valid x) (ha : ContDiffAt ℝ ∞ a x) (hp : Grade p (a x))
    (he : F.ext a =ᶠ[𝓝 x] 0) (hc : ContDiffAt ℝ ∞ c x) (hf : F.Barrier d x) :
    F.weight x * ((p:ℝ)*c x^2*F.rateEnergy a d x) ≤
      F.divergence (fun y i => c y ^ 2 * F.flux a y i) x +
      F.weight x * (2*c x^2*F.energy (F.trace a) x +
        2*eval (F.co x) (F.gradient c x)*F.energy a x) := by
  obtain ⟨C,n,s,t,r,hC,hs,ht,hr,hJ⟩ := hf
  have hm : alt (F.nabla a x) = 0 := (F.exterior a x).trans he.eq_of_nhds
  have hh := (F.jet x).cut_estimate h.pos.posSemidef hp (h.curvature_action ha) hm
    (h.grad_closed ha he) (F.drift x) hC hs ht hJ (c x) (F.gradient c x)
  rw [h.divergence_cut ha hc,← mul_add,rateEnergy,hr,← add_assoc]
  exact mul_le_mul_of_nonneg_left hh h.positive.le

theorem localize (q : X → Y) (hq : ∀ x ∈ S, ContDiffAt ℝ ∞ q x) (hc : tsupport q ⊆ S) :
    ContDiff ℝ ∞ q := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ S
  · exact hq x hx
  exact (contDiffAt_const (c:=0)).congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp (mt (@hc x) hx))

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [μ.IsAddHaarMeasure]

theorem integral_divergence (F : Field X I) {q : X → I → ℝ}
    (h : ∀ i, ContDiff ℝ ∞ (fun x => q x i))
    (hc : ∀ i, HasCompactSupport fun x => q x i) :
    Integrable (F.divergence q) μ ∧ (∫ x, F.divergence q x ∂μ) = 0 := by
  have hi (i : I) : Integrable (fun x => part (F.e i) (fun y => q y i) x) μ :=
    (Minors.smooth_partial (h i) _).continuous.integrable_of_hasCompactSupport
      (Minors.compact_partial (hc i) _)
  unfold divergence
  refine ⟨integrable_finsetSum _ fun i _ => hi i,?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact Finset.sum_eq_zero fun i _ => Minors.integral_partial (h i) (hc i) (F.e i)

end Field

end Bochner
end Paper
end
