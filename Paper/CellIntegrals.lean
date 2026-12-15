module

public import Paper.Knothe
public import Paper.MeanRate

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Cells
open Real Scalar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} {L : ι → E →L[ℝ] ℝ} {a b : ι → ℝ} {i j : ι} {x y : E}
    {r s : ℝ} {S : Set E}

variable {f g : E → ℝ} {J F G : Set E} {η : ℝ} {m k : ℕ}

open Triangle
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {φ : E → ℝ}
    {u v w : E → ℝ} {δ ε α β A B C D H : ℝ} {n l : ℕ}

namespace Partition
variable (P : Partition μ J φ η m)

/-! ## Local functions on a finite partition -/

def glue (g : Fin (m+1) → E → ℝ) (x : E) :=
  ∑ i, (P.part i).indicator (g i) x

variable {Q : Fin (m+1) → E → ℝ}

omit [BorelSpace E] in
theorem glue_eq (Q : Fin (m+1) → E → ℝ) {i} (hx : x ∈ P.part i) : P.glue Q x = Q i x := by
  rw [glue,Finset.sum_eq_single i,Set.indicator_of_mem hx]
  · intro j _ hj
    exact Set.indicator_of_notMem (fun h => Set.disjoint_left.mp (P.disjoint hj) h hx) _
  · exact fun hn => (hn (Finset.mem_univ _)).elim

theorem glue_integrable (hq : ∀ i, IntegrableOn (Q i) (P.part i) μ) :
    IntegrableOn (P.glue Q) J μ := by
  apply Integrable.integrableOn
  exact integrable_finsetSum _ fun i _ =>
    (hq i).integrable_indicator (P.open_part i).measurableSet

theorem glue_meas (hq : ∀ i, ContinuousOn (Q i) (P.part i)) :
    AEStronglyMeasurable (P.glue Q) (μ.restrict J) := by
  apply Measurable.aestronglyMeasurable
  apply Finset.measurable_fun_sum
  intro i _
  classical
  rw [← Set.piecewise_eq_indicator]
  exact (hq i).measurable_piecewise continuousOn_const (P.open_part i).measurableSet

theorem glue_integral (hj : MeasurableSet J) (hq : ∀ i, IntegrableOn (Q i) (P.part i) μ) :
    ∫ x in J, P.glue Q x ∂μ = ∑ i, ∫ x in P.part i, Q i x ∂μ := by
  rw [← P.sum_integrals hj (P.glue_integrable hq)]
  exact Finset.sum_congr rfl fun i _ =>
    setIntegral_congr_fun (P.open_part i).measurableSet fun _ hx => P.glue_eq _ hx

/-- Contributions from disjoint receiving cells never exceed the total. -/
theorem receive {T : Set E} (ht : MeasurableSet T) (hj : MeasurableSet J)
    (hH : IntegrableOn f T μ) (hp : ∀ x ∈ T, 0 ≤ f x) (b : Fin (m+1) → ℝ)
    (hq : ∀ i, IntegrableOn (Q i) (P.part i) μ ∧
      ∫ x in P.part i, Q i x ∂μ ≤ ∫ x in T ∩ cell P.L b i, f x ∂μ) :
    IntegrableOn (P.glue Q) J μ ∧ ∫ x in J, P.glue Q x ∂μ ≤ ∫ x in T, f x ∂μ := by
  let W i := T ∩ cell P.L b i
  have hd : Pairwise (Function.onFun Disjoint W) :=
    fun i j hij => (pairwise P.L b (mem_univ i) (mem_univ j) hij).mono
      inter_subset_right inter_subset_right
  have hm (i) : MeasurableSet (W i) := ht.inter (isOpen_cell _ _ _).measurableSet
  have hs (i) : W i ⊆ T := inter_subset_left
  refine ⟨P.glue_integrable (fun i => (hq i).1),?_⟩
  rw [P.glue_integral hj (fun i => (hq i).1)]
  refine le_trans (Finset.sum_le_sum (fun i _ => (hq i).2)) ?_
  rw [← integral_iUnion_fintype hm hd (fun i => hH.mono_set (hs i))]
  exact setIntegral_mono_set hH ((ae_restrict_mem ht).mono fun _ hx => hp _ hx)
    (Eventually.of_forall fun _ hx => iUnion_subset hs hx)

end Partition

end Cells
end Paper
end
