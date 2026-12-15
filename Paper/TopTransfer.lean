module

public import Paper.PolynomialTransfer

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

open Homogeneous
variable {n : ℕ} [NeZero n] {V : Set X → Prop}

/-! ## The top-degree density is preserved in both limits -/

def TestTop (V : Set X → Prop) : Prop :=
  ∀ D, V D → ∀ f : Y → ℝ, Continuous f → HasCompactSupport f →
    H.tested b D (Fintype.card I) f = (∫ y, f y) • 1

theorem extend_top (hv : DenseClass V) (h : H.TestTop b V) : H.TestTop b Rounded := by
  intro D hd f hf hc
  obtain ⟨Z,hz,hZ⟩ := hv D hd
  exact tendsto_nhds_unique_of_eventuallyEq (H.regular_limit b hz hf hc _)
    tendsto_const_nhds (Eventually.of_forall fun k => h _ (hZ k) f hf hc)

theorem top_compact (h : H.TestTop b Rounded) (hd : Rounded D) (ho : IsCompact O) :
    H.sectionMatrix b D (Fintype.card I) O = volume.real O • 1 := by
  obtain ⟨g,hg⟩ := Cutoffs.exists ho
  exact tendsto_nhds_unique_of_eventuallyEq (H.compact_matrix b hd ho hg _)
    ((hg.volume_limit ho).smul_const _)
    (Eventually.of_forall fun k => h _ hd _ (hg.cont k) (hg.compact ho k))

theorem top_transfer (hv : DenseClass V) (h : H.TestTop b V)
    (hd : Rounded D) (ho : MeasurableSet O) (hO : Bornology.IsBounded O) :
    H.sectionMatrix b D (Fintype.card I) O = volume.real O • 1 := by
  exact tendsto_nhds_unique_of_eventuallyEq (H.inner_matrix b hd ho hO _)
    ((inner_volume ho hO).smul_const _) (Eventually.of_forall fun C =>
      H.top_compact b (H.extend_top b hv h) hd (InnerLimit.compact C))

end Upper

end Sections
end Paper
end
