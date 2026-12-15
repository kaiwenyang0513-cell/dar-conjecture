module

public import Paper.BandHessian
public import Paper.HeightComparison
public import Paper.FromPolynomials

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

/-! ## Simultaneous second-order data on a dense rational family -/

namespace Series
variable {B} (S : B.Series)

theorem derivatives (p : Param B.k) :
    ∀ᵐ w ∂B.ref.restrict (B.innerLabels p),
      Jet (Upper.realize B.frame) (Upper.dual _ w) (B.height w p) (B.actual p w) ∧
      ∀ j, (S.family w).mat j p = (S.family w).mass p • Compound.lift j (B.actual p w) := by
  filter_upwards [S.twice p,ae_all_iff.mpr (S.equality p),
    ae_restrict_mem (B.inner_measurable p)] with w hw he hm
  have hc := B.inner_subset p hm
  obtain ⟨_,hu,_⟩ := (show ∃ u ∈ B.valid p, B.split.slope u = w from hc)
  have hh := B.chart.jet B.frame (B.regular ⟨_,hu⟩) (B.lift_gradient hc).1 hw
  rw [(B.lift_gradient hc).2] at hh
  exact ⟨hh,he⟩

theorem sample_graphs :
    ∀ᵐ w ∂B.ref, ∀ u ∈ B.M, B.split.slope u = w →
      (S.family w).Samples (B.rational u) (Upper.realize B.frame) (Upper.dual _ w) (B.height w) := by
  have hd : ∀ᵐ w ∂B.ref, ∀ p ∈ Samples.grid (Param B.k), w ∈ B.innerLabels p →
      Jet (Upper.realize B.frame) (Upper.dual _ w) (B.height w p) (B.actual p w) ∧
        ∀ j, (S.family w).mat j p = (S.family w).mass p • Compound.lift j (B.actual p w) :=
    (ae_ball_iff (Samples.countable _)).mpr fun p _ =>
      (ae_restrict_iff' (B.inner_measurable p)).mp (S.derivatives p)
  filter_upwards [hd] with w hw
  rintro u hu rfl
  refine ⟨fun p hp => ⟨_,hw p hp.1 ⟨u,⟨hu,hp.2⟩,rfl⟩⟩,
    range ((↑) : ℚ → ℝ) ∩ Ioo 0 1,Samples.dense_relative Rat.denseRange_cast isOpen_Ioo,?_⟩
  rintro p hp q hq _ ⟨⟨t,rfl⟩,ht,h₁⟩
  have ha : 0 < 1-(t:ℝ) := sub_pos.mpr h₁
  have hz := (G.cone _ _).add ((G.cone _ _).scale hp.2 ha) ((G.cone _ _).scale hq.2 ht)
  have hx := B.active_valid p (show u ∈ B.active p from ⟨hu,hp.2⟩)
  have hy := B.active_valid q (show u ∈ B.active q from ⟨hu,hq.2⟩)
  have hv := B.active_valid _ (show u ∈ B.active ((1-(t:ℝ)) • p+(t:ℝ) • q) from ⟨hu,hz⟩)
  refine ⟨⟨Samples.combination hp.1 hq.1 _,hz⟩,B.height_linear
    ⟨u,hx,rfl⟩ ⟨u,hy,rfl⟩ ⟨u,hv,rfl⟩,fun e f => ?_⟩
  rw [map_add,map_smul,map_smul]
  exact B.graph_comparison hx hy hv ha ht _ _

theorem data :
    ∀ᵐ w ∂B.ref, ∀ u ∈ B.M, B.split.slope u = w →
      FaceGrowth.Data (G.region u B.split.project) (S.family w).mass (S.family w).hessian := by
  filter_upwards [S.tests,S.sample_graphs] with w ht hs
  exact fun u hu he => Family.Samples.data (ht u hu he) (hs u hu he)

end Series

end Band

end Coordinate

end Sections
end Paper
end
