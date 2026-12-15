module

public import Paper.ProductFields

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

namespace Coordinate
open WithLp Compound DirectionsLemma
variable {k m n : ℕ} {v : Fin k → X} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y]

open Module
variable {G : Generators K L} {C : Split X k m}

namespace Band
variable (B : Band G)

open Homogeneous
open scoped MatrixOrder
variable {p q : Param B.k} {j : ℕ} {w : Rn B.m}

/-! ## One common exceptional set for all rays and exterior-product tests -/

def rational (u : X) := Samples.grid (Param B.k) ∩ G.region u B.split.project

theorem pair_ae {P : Rn B.m → Param B.k → Param B.k → Prop}
    (h : ∀ p q, ∀ᵐ w ∂B.ref.restrict (B.overlap p q), P w p q) :
    ∀ᵐ w ∂B.ref, ∀ u ∈ B.M, B.split.slope u = w →
      ∀ p ∈ B.rational u, ∀ q ∈ B.rational u, P w p q := by
  have he : ∀ᵐ w ∂B.ref, ∀ p ∈ Samples.grid (Param B.k),
      ∀ q ∈ Samples.grid (Param B.k), w ∈ B.overlap p q → P w p q :=
    (ae_ball_iff (Samples.countable _)).mpr fun p _ =>
      (ae_ball_iff (Samples.countable _)).mpr fun q _ =>
      (ae_restrict_iff' (B.overlap_measurable p q)).mp (h p q)
  filter_upwards [he] with w hw
  rintro u hu rfl p hp q hq
  exact hw p hp.1 q hq.1 ⟨⟨u,⟨hu,hp.2⟩,rfl⟩,⟨u,⟨hu,hq.2⟩,rfl⟩⟩

namespace Series
variable {B} (S : B.Series)

theorem tests :
    ∀ᵐ w ∂B.ref, ∀ u ∈ B.M, B.split.slope u = w →
      (S.family w).Tests (G.region u B.split.project) (B.rational u) := by
  have hc (j : ℕ) : ∃ T : Set (Matrix (Fin B.m) (Fin j) ℝ), T.Countable ∧ Dense T := by
    let : TopologicalSpace.SeparableSpace (Matrix (Fin B.m) (Fin j) ℝ) :=
      inferInstanceAs (TopologicalSpace.SeparableSpace (Fin B.m → Fin j → ℝ))
    exact TopologicalSpace.exists_countable_dense _
  choose T hT hD using hc
  have hr (j) (hj : j ≤ Fintype.card (Fin B.m)) :=
    B.pair_ae (P:=fun w p q => (S.family w).Ray j p q) (fun p q => S.rays p q hj)
  have ht (j) (hj : j < Fintype.card (Fin B.m)) (F : Matrix (Fin B.m) (Fin j) ℝ) :=
    B.pair_ae (P:=fun w p q => (S.family w).rootTest F p + (S.family w).rootTest F q ≤
      (S.family w).rootTest F (p+q)) (fun p q => S.products p q hj F)
  filter_upwards [S.normalized,ae_all_iff.mpr fun j => ae_all_iff.mpr (hr j),
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj => (ae_ball_iff (hT j)).mpr fun F _ =>
      ht j hj F] with w hw hr' ht'
  intro u hu he
  exact ⟨G.cone _ _,inter_subset_right,
    Samples.dense_relative (Samples.dense _) (G.cone _ _).isOpen,
    ⟨_,B.hub_mem hu,hw⟩,fun j hj => hr' j hj _ hu he,
    fun j hj => ⟨T j,hD j,fun F hF => ht' j hj F hF _ hu he⟩⟩

end Series

end Band

end Coordinate

end Sections
end Paper
end
