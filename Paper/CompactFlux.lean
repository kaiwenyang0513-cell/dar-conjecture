module

public import Paper.Localization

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
variable {S : Set X}

theorem zero_div {q : X → I → ℝ} (F : Field X I)
    (hq : ∀ i, tsupport (fun y => q y i) ⊆ S) (hx : x ∉ S) :
    F.divergence q x = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have he := notMem_tsupport_iff_eventuallyEq.mp (mt (@hq i x) hx)
  rw [part,he.fderiv_eq]
  simp

omit [NormedSpace ℝ X] in
theorem square_sub (c q : X → ℝ) :
    tsupport (fun x => c x ^ 2 * q x) ⊆ tsupport c := by
  simp only [sq]
  exact tsupport_mul_subset_left.trans tsupport_mul_subset_left

theorem square_smooth (hc : ContDiff ℝ ∞ c) (q : X → ℝ)
    (h : ∀ x ∈ tsupport c, ContDiffAt ℝ ∞ q x) :
    ContDiff ℝ ∞ (fun x => c x ^ 2 * q x) :=
  localize _ (fun x hx => (hc.contDiffAt.pow 2).mul (h x hx)) (square_sub c q)

theorem Valid.smooth_rate (h : F.Valid x) (ha : ContDiffAt ℝ ∞ a x)
    (hf : ContDiffAt ℝ ∞ c x) : ContDiffAt ℝ ∞ (F.rateEnergy a c) x := by
  have hm := h.co.mul h.speed
  have ht : ContDiffAt ℝ ∞ (fun y => (F.co y * (F.jet y).A).trace) x :=
    (Matrix.traceLinearMap I ℝ ℝ).toContinuousLinearMap.contDiff.contDiffAt.comp x hm
  have hr : ContDiffAt ℝ ∞ (fun y => slot (F.co y * (F.jet y).A)) x :=
    ((rate hm (0:X)).linear slot).smooth
  have hh : ContDiffAt ℝ ∞ (fun y => energyRate (F.co y) (F.jet y).A (a y)) x := by
    simp only [energyRate,_root_.sub_apply,_root_.smul_apply]
    exact (ht.smul ha).sub (hr.clm_apply ha)
  exact (h.metric_smooth hh ha).add (hf.mul (h.metric_smooth ha ha))

theorem Valid.smooth_cut (h : F.Valid x) (hc : ContDiffAt ℝ ∞ c x) :
    ContDiffAt ℝ ∞ (fun y => eval (F.co y) (F.gradient c y)) x := by
  have hg (i : I) := part_smooth hc (F.e i)
  exact ContDiffAt.sum fun i _ => (hg i).mul (ContDiffAt.sum fun j _ =>
    ((h.inverse i).entry i j).smooth.mul (hg j))

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure]

theorem divergence_zero (F : Field X I) (hs : IsCompact S) {q : X → I → ℝ}
    (h : ∀ i, ContDiff ℝ ∞ (fun x => q x i)) (hi : ∀ i, tsupport (fun y => q y i) ⊆ S) :
    IntegrableOn (F.divergence q) S μ ∧ (∫ x in S, F.divergence q x ∂μ) = 0 := by
  have hk (i) : HasCompactSupport (fun y => q y i) :=
    HasCompactSupport.of_support_subset_isCompact hs ((subset_closure).trans (hi i))
  obtain ⟨hI,hv⟩ := F.integral_divergence (μ:=μ) h hk
  refine ⟨hI.integrableOn,?_⟩
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hx => F.zero_div hi hx)]

end Field

end Bochner
end Paper
end
