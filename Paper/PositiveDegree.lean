module

public import Paper.NormalMinimum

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

/-! ## Proposition 7.1, positive degrees

Tests of the period coordinates live in a common interior compact set.
Only the representative at the last time has to be supplied. -/

theorem Pair.positive_degree [Nonempty I] (H : Pair K L) (ht : t ∈ Ico 0 1)
    (hn : gap K L N.pole ≤ 0) (hp : 0 < p)
    (hw : ∃ J, IsCompact J ∧ J ⊆ N.domain K L 0 ∧ P.supported J)
    (hne : ∃ α, P.represents (N.domain K L t) α)
    (μ : Measure X) [μ.IsAddHaarMeasure] :
    AntitoneOn (N.minimum K L μ P) (Icc 0 t) := by
  let G := (N.chart K L).frame.model
  have hi : Icc 0 t ⊆ Ico (0:ℝ) 1 := fun _ hx => ⟨hx.1,hx.2.trans_lt ht.2⟩
  obtain ⟨U,b,hb⟩ := H.normal_band isCompact_Icc hi hn
  obtain ⟨J,hJ,hj,hw'⟩ := hw
  have hw (r : ℝ) (hr : r ∈ Icc 0 t) :
      ∃ T, IsCompact T ∧ T ⊆ G.family.domain r ∧ P.supported T :=
    ⟨J,hJ,hj.trans (H.domain_nested N hr.1 (hi hr).2),hw'⟩
  have hm : t ∈ Icc 0 t := ⟨ht.1,le_rfl⟩
  obtain ⟨s,hs,α,hα⟩ := hb.band.extend_period hm (hw _ hm) hne G.e
  have ha (r : ℝ) (hr : r ∈ Icc 0 t) :
      ∃ β, P.represents ((G.family.expand G.e P s).domain r) β := by
    refine ⟨α,?_,hα.2⟩
    exact fun x hx => hα.1 x (H.nested (N.ne_zero x) hr.2 ht.2 hs.1.le hx)
  have h := Bochner.Model.decrease (hb.restrict hs) hp ordConnected_Icc hw ha μ
  intro a ha' c hc hac
  rw [H.minimum_eq (hi hc),H.minimum_eq (hi ha')]
  exact h ha' hc hac

end NormalChart
end Paper
end
