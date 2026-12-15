module

public import Paper.WeakBochner
public import Paper.MinimumCompletion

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

open Quadratic

/-! ## Scalar tests for a weak divergence equation -/

def probe (e : I → X) (T : I → Op I) (c : X → ℝ) (α : Total I) (x : X) :=
  ∑ i, part (e i) c x • T i α

omit [Nonempty I] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem probe_smooth (e : I → X) (T : I → Op I) (h : ContDiff ℝ ∞ c) (α : Total I) :
    ContDiff ℝ ∞ (probe e T c α) :=
  ContDiff.sum fun _ _ => ((h.fderiv_right (by simp)).clm_apply contDiff_const).smul contDiff_const

omit [Nonempty I] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem off (c : X → ℝ) (hx : x ∉ tsupport c) (v : X) : part v c x = 0 := by
  rw [part,(notMem_tsupport_iff_eventuallyEq.mp hx).fderiv_eq]
  simp

omit [Nonempty I] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem probe_off (e : I → X) (T : I → Op I) (hx : x ∉ tsupport c) (α : Total I) :
    probe e T c α x = 0 := by
  simp only [probe,off c hx,zero_smul,Finset.sum_const_zero]

omit [Nonempty I] [LinearOrder I] [FiniteDimensional ℝ X] [BorelSpace X] [μ.IsAddHaarMeasure]
    [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem integrable_scalar (hc : MemLp c 2 μ) (ha : MemLp a 2 μ) :
    Integrable (fun x => c x • a x) μ := by
  refine (product hc ha).mono' (hc.aestronglyMeasurable.smul ha.aestronglyMeasurable) ?_
  exact Eventually.of_forall (fun x => (norm_smul (c x) (a x)).le)

omit [Nonempty I] [LinearOrder I] [FiniteDimensional ℝ X] in
theorem weak_test (e : I → X) (G : I → X → Total I)
    (hg : ∀ K : Set X, IsCompact K → K ⊆ U → ∀ i, MemLp (G i) 2 (μ.restrict K)) :
    Blur.Weak μ e U G ↔ ∀ (c : X → ℝ), ContDiff ℝ ∞ c → HasCompactSupport c →
      tsupport c ⊆ U → ∀ α : Total I, (∫ x in tsupport c,
        ∑ i, part (e i) c x * (α ⬝ᵥ G i x) ∂μ) = 0 := by
  have he (c : X → ℝ) (hc : ContDiff ℝ ∞ c) (hk : HasCompactSupport c) (hi : tsupport c ⊆ U)
      (α : Total I) :
      α ⬝ᵥ (∑ i, ∫ x, part (e i) c x • G i x ∂μ) =
      ∫ x in tsupport c, ∑ i, part (e i) c x * (α ⬝ᵥ G i x) ∂μ := by
    let L : Total I →L[ℝ] ℝ := LinearMap.toContinuousLinearMap {
      toFun := fun z => α ⬝ᵥ z
      map_add' := dotProduct_add α
      map_smul' := fun _ _ => dotProduct_smul _ _ _ }
    have ht (i : I) : IntegrableOn (fun x => part (e i) c x • G i x) (tsupport c) μ :=
      integrable_scalar (((hc.continuous_fderiv (by simp)).clm_apply continuous_const)
        |>.memLp_of_hasCompactSupport (p:=2) (hk.fderiv_apply ℝ (e i))) (hg _ hk hi _)
    have hs (i) : IntegrableOn (fun x => part (e i) c x * (α ⬝ᵥ G i x)) (tsupport c) μ := by
      exact (L.integrable_comp (ht i)).congr (Eventually.of_forall fun x => dotProduct_smul _ _ _)
    rw [dotProduct_sum,integral_finsetSum _ (fun i _ => hs i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hq (x : X) (hx : x ∉ tsupport c) : part (e i) c x • G i x = 0 := by rw [off c hx,zero_smul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hq]
    exact (L.integral_comp_comm (ht i)).symm.trans (integral_congr_ae
      (Eventually.of_forall fun x => dotProduct_smul _ _ _))
  constructor
  · intro h c hc hk hi α
    rw [← he c hc hk hi,h c hc hk hi,dotProduct_zero]
  intro h c hc hk hi
  apply dotProduct_eq_zero
  intro α
  rw [dotProduct_comm,he c hc hk hi,h c hc hk hi α]

end Field

end Bochner
end Paper
end
