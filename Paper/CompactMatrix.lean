module

public import Paper.CutoffIntegral

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {K L D : Set X} {μ : Measure X} [μ.IsAddHaarMeasure]

local notation "d" => Module.finrank ℝ X

namespace Sections
open ConvexVol.Radial Metric SupportSets CutFamily
variable {P Q R : Set X} {s γ ε η a b α β r : ℝ} {N : ℕ} [NeZero N] {U : Rotation X N}
    {u x y z : X}

open WithLp Module
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {b₀ c₀ z₀ : Y} {v : X} {t : ℝ}

open Matrix Compound
open scoped MatrixOrder
variable {I : Type*} [LinearOrder I] [Fintype I] {p m : ℕ}
    {O : Set Y}

namespace Upper
variable (H : Upper X Y) (b : OrthonormalBasis I ℝ Y)
omit [MeasurableSpace X] [BorelSpace X]

open TopologicalSpace
variable {A : ℕ → NonemptyCompacts X} {U₀ : NonemptyCompacts X} {S T : Set Y}
    {f : Y → ℝ}

/-! ## Compact-set values of the matrix measure -/

theorem compact_matrix (hd : Rounded D) (ho : IsCompact O) {g : ℕ → Y → ℝ}
    (h : Cutoffs O g) (p : ℕ) :
    Tendsto (fun k => H.tested b D p (g k)) atTop (𝓝 (H.sectionMatrix b D p O)) := by
  let W := cthickening 1 O
  have hw : IsCompact W := ho.cthickening
  have hi : H.pull D O ⊆ H.pull D W :=
    fun _ hy => ⟨hy.1,self_subset_cthickening _ hy.2⟩
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  have ha : AEMeasurable (H.grad D) (volume.restrict (H.pull D W)) :=
    ((H.grad_continuous hd).mono inter_subset_left).aemeasurable (H.pull_measurable hd hw.measurableSet)
  have hl := h.dominated (H.entries b hd hw.measurableSet hw.isBounded p i j) ha
  have he : (∫ y in H.pull D W, O.indicator (fun _ => (1:ℝ)) (H.grad D y) *
      H.density b D p y i j) = H.sectionMatrix b D p O i j := by
    rw [sectionMatrix,Matrix.of_apply]
    have hm := H.pull_measurable hd ho.measurableSet
    rw [← inter_eq_left.mpr hi,← Measure.restrict_restrict hm,← integral_indicator hm]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (H.pull_measurable hd hw.measurableSet)] with y hy
    by_cases hm : H.grad D y ∈ O
    · rw [indicator_of_mem hm,one_mul,indicator_of_mem (show y ∈ H.pull D O from ⟨hy.1,hm⟩)]
    rw [indicator_of_notMem hm,zero_mul,indicator_of_notMem (show y ∉ H.pull D O from
      fun h => hm h.2)]
  rw [he] at hl
  exact hl.congr fun k => (H.tested_on b inter_subset_left (h.supp k) Subset.rfl i j).symm

end Upper

end Sections
end Paper
end
