module

public import Paper.PositiveDegree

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

open Bochner.Minimum DeRham Compound
variable {p : ℕ} {P : Periods X p} [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure]

/-! ## Terminal trials for the upper bound of §8 -/

theorem Pair.integrable (H : Pair K L) (ht : t ∈ Ico 0 1)
    (hn : gap K L N.pole ≤ 0) (μ : Measure X) [μ.IsAddHaarMeasure] (α : Smooth X p) :
    IntegrableOn (N.energyDensity K L t α) (N.domain K L t) μ := by
  obtain ⟨U,b,hb⟩ := H.normal_band (isCompact_singleton (x:=t)) (singleton_subset_iff.mpr ht) hn
  have hc := hb.band.corridor (mem_singleton t)
  refine (hc.integrable (encode_smooth N.e.toBasis α).continuous μ).congr ?_
  exact (ae_restrict_mem (H.domain_open N t).measurableSet).mono fun _ hx =>
    (H.density_eq ht α hx).symm

omit [μ.IsAddHaarMeasure] in
theorem Pair.minimum_le (H : Pair K L) (ht : t ∈ Ico 0 1) (hn : gap K L N.pole ≤ 0)
    {α : Smooth X p} (ha : P.represents (N.domain K L t) α) (μ : Measure X) :
    N.minimum K L μ P t ≤ N.energy K L μ t α := by
  obtain ⟨U,b,hb⟩ := H.normal_band (isCompact_singleton (x:=t)) (singleton_subset_iff.mpr ht) hn
  have hc := hb.band.corridor (mem_singleton t)
  rw [H.minimum_eq ht,H.energy_eq ht]
  exact hc.least (S:=P.trials N.e.toBasis (N.domain K L t)) ⟨α,ha,rfl⟩

theorem Pair.trial [Nonempty I] (H : Pair K L) (ht : t ∈ Ico 0 1)
    (hn : gap K L N.pole ≤ 0) (hp : 0 < p)
    (hw : ∃ J, IsCompact J ∧ J ⊆ N.domain K L 0 ∧ P.supported J)
    (hne : ∃ α, P.represents (N.domain K L t) α) {α : Smooth X p}
    (ha : P.represents (N.domain K L 0) α) (hr : 0 < r)
    (μ : Measure X) [μ.IsAddHaarMeasure] :
    ∃ β, P.represents (N.domain K L t) β ∧
      N.energy K L μ t β < N.energy K L μ 0 α + r := by
  have h := H.positive_degree ht hn hp hw hne μ (left_mem_Icc.mpr ht.1)
    (right_mem_Icc.mpr ht.1) ht.1
  have hu := H.minimum_le ⟨le_rfl,zero_lt_one⟩ hn ha μ
  have hi : N.minimum K L μ P t < N.energy K L μ 0 α + r :=
    (h.trans hu).trans_lt (lt_add_of_pos_right _ hr)
  obtain ⟨_,⟨β,hβ,rfl⟩,h'⟩ := exists_lt_of_csInf_lt
    (Set.Nonempty.image (N.energy K L μ t) (show {β | P.represents (N.domain K L t) β}.Nonempty
      from hne)) hi
  exact ⟨β,hβ,h'⟩

end NormalChart
end Paper
end
