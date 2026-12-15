module

public import Paper.ScalarMass
public import Paper.ScalarSlope

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

open ConvexVol.Radial Metric SupportSets CutFamily
open scoped ContDiff
open Sections Sections.SmoothBody Matrix Module
open scoped Matrix.Norms.Operator MatrixOrder
namespace NormalChart
variable {X Y I : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [LinearOrder I] [Fintype I]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] {K L D : Set Y} {i j : I} {x v : X}
    {s t r : ℝ} {z : ℝ × X} {u w : Y}
variable {N : NormalChart X Y I}

variable [Nontrivial Y] {A : Set ℝ} {U T : Set X}

open Equality
variable {a b c d q : ℝ} {F G : Y → ℝ} {y : Y}

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    {f : X → ℝ} {W : Set X}

/-! ## Integration in a labelled part of a slab -/

def part (N : NormalChart X Y I) (K L : Set Y) (W : Set X) (a c : ℝ) :=
  N.slab K L a c ∩ Prod.snd ⁻¹' W

omit [FiniteDimensional ℝ X] [Nontrivial Y] in
theorem Pair.part_measurable (H : Pair K L) (N : NormalChart X Y I) (a c : ℝ)
    (hm : MeasurableSet W) : MeasurableSet (N.part K L W a c) :=
  (H.slab_measurable _ _ _).inter (hm.preimage measurable_snd)

theorem Pair.slab_integrable (H : Pair K L) (hn : gap K L N.pole ≤ 0)
    (ha : 0 ≤ a) (hc : c < 1) (μ : Measure X) [μ.IsAddHaarMeasure] :
    IntegrableOn (N.mass K L) (N.slab K L a c) (volume.prod μ) := by
  have hi : Icc a c ⊆ Ico (0:ℝ) 1 := fun _ h => ⟨ha.trans h.1,h.2.trans_lt hc⟩
  obtain ⟨U,hu,hh⟩ := H.confines isCompact_Icc hi hn
  refine ((H.mass_continuous N).continuousOn.integrableOn_compact
    ((show IsCompact (Icc a c) from isCompact_Icc).prod hu)).mono_set ?_
  exact fun z hz => ⟨Ioc_subset_Icc_self hz.1,hh _ (Ioc_subset_Icc_self hz.1) hz.2⟩

theorem Pair.part_integral (H : Pair K L) (hn : gap K L N.pole ≤ 0)
    (ha : 0 ≤ a) (hc : c < 1) (hac : a ≤ c) (hm : MeasurableSet W)
    (μ : Measure X) [μ.IsAddHaarMeasure] :
    (∫ z in N.part K L W a c, N.mass K L z ∂(volume.prod μ)) =
      ScalarFlux.primitive (N.moment K L μ W (fun _ => 1)) a c := by
  have hp := H.part_measurable N a c hm
  have hi : IntegrableOn (N.mass K L) (N.part K L W a c) (volume.prod μ) :=
    (H.slab_integrable hn ha hc μ).mono_set inter_subset_left
  rw [← integral_indicator hp,integral_prod _ (hi.integrable_indicator hp),
    ScalarFlux.primitive,intervalIntegral.integral_of_le hac,← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  by_cases hs : s ∈ Ioc a c
  · rw [indicator_of_mem hs,moment,Measure.restrict_restrict (H.domain_open N s).measurableSet,
      ← integral_indicator ((H.domain_open N s).measurableSet.inter hm)]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    dsimp only
    by_cases hx : x ∈ N.domain K L s ∩ W
    · rw [indicator_of_mem (show (s,x) ∈ N.part K L W a c from ⟨⟨hs,hx.1⟩,hx.2⟩),
        indicator_of_mem hx,mul_one]
    rw [indicator_of_notMem (show (s,x) ∉ N.part K L W a c from
      fun h => hx ⟨h.1.2,h.2⟩),indicator_of_notMem hx]
  rw [indicator_of_notMem hs]
  exact integral_eq_zero_of_ae (Eventually.of_forall fun x =>
    indicator_of_notMem (show (s,x) ∉ N.part K L W a c from fun h => hs h.1.1) _)

variable {J : Type*}

structure Labels (N : NormalChart X Y I) (K L : Set Y) (F : Y → ℝ) (b : ℝ) (J : Type*) where
  value : J → ℝ
  piece : J → Set X
  measurable : ∀ i, MeasurableSet (piece i)
  disjoint : Pairwise (Function.onFun Disjoint piece)
  covers : ∀ x ∈ N.domain K L b, ∃ i, x ∈ piece i
  agrees : ∀ i, ∀ x ∈ piece i, F (N.u x) = value i

namespace Labels
variable (C : Labels N K L F b J)

def localMass (μ : Measure X) (i : J) (t : ℝ) :=
  N.moment K L μ (C.piece i) (fun _ => 1) t

def masses (μ : Measure X) (h : a ≤ b) (i : J) (t : ℝ) :=
  C.localMass μ i (projIcc a b h t)

theorem continuous (H : Pair K L) (hn : gap K L N.pole ≤ 0) (h : Layer K L F a b)
    (μ : Measure X) [μ.IsAddHaarMeasure] (i : J) :
    Continuous (C.masses μ h.ordered i) := by
  have hi : Icc a b ⊆ Ico (0:ℝ) 1 := fun _ hs => ⟨h.lower.le.trans hs.1,
    hs.2.trans_lt h.upper⟩
  exact (H.moment_continuous isCompact_Icc hi hn (continuous_const (y:=(1:ℝ)))
    (C.piece i) μ).comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun s => (projIcc a b h.ordered s).property)

omit [FiniteDimensional ℝ X] [Nontrivial Y] [BorelSpace X] [μ.IsAddHaarMeasure] in
theorem masses_eq (h : a ≤ b) (ht : t ∈ Icc a b) (μ : Measure X) (i : J) :
    C.masses μ h i t = C.localMass μ i t := by
  rw [masses,projIcc_of_mem h ht]

end Labels

end NormalChart
end Paper
end
