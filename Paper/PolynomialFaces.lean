module

public import Paper.Facets
public import Paper.SectionSlots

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

/-! ## Proposition 5.2 from the root inequality of Lemma 5.1

All parameter pairs on the open sector use the same measurable family
and reference measure. The almost-everywhere Hessian statement is
made separately for each fixed pair, as in the manuscript. -/

namespace Band

variable [Nontrivial X] {B : Band G}

structure Conclusions (S : B.Series) : Prop where
  finite : IsFiniteMeasure B.normalMeasure
  common : Piece G B.M B.normalMeasure B.split.project S.atNormal
  area : ∀ a b, G.inside a b →
    Presents B.M B.normalMeasure B.split.project (G.body a b)
      (chartLaw G B.split.project S.atNormal a b)
  hessian : ∀ a b, G.inside a b →
    ∀ᵐ u ∂B.normalMeasure,
      ∀ᵐ z ∂volume.restrict (interior (G.closedFace u B.split.project a b)),
        B.Twice u (a,b,z) ∧ ∀ v : Horizontal B.k B.m,
          ⟪B.fullHess u (a,b,z) v,v⟫ =
          Compound.eval ((S.atNormal u).hessian (a,b,z)) (B.residual u v).ofLp
  facets : B.m = 0 → ∀ u ∈ B.M, B.raw = Measure.dirac u ∧
    ∀ p, (S.atNormal u).mass p = 1 ∧ (S.atNormal u).hessian p = 0

theorem conclusion (hm : B.M.Nonempty) :
    ∃ S : B.Series, Conclusions S := by
  obtain ⟨S⟩ := B.series hm
  exact ⟨S,B.finite_normal hm,S.piece,fun _ _ => S.presents,
    fun _ _ => S.hessian_formula,fun he u hu => ⟨B.facet_raw he hu,S.facet_density he hu⟩⟩

end Band

theorem proposition_5_2 [Nontrivial X] (G : Generators K L) :
    ∃ B : ℕ → Band G, (Pairwise fun i j => Disjoint (B i).M (B j).M) ∧
      ((⋃ i, (B i).M) = sphere (0:X) 1) ∧
      ∀ i, (B i).M.Nonempty → ∃ S : (B i).Series, Band.Conclusions S := by
  obtain ⟨B,hB,hU⟩ := partition G
  exact ⟨B,hB,hU,fun _ hm => Band.conclusion hm⟩

end Coordinate

end Sections
end Paper
end
