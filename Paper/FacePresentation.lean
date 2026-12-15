module

public import Paper.FaceReference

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

variable {V : Set X} {T : Set (Rn B.k)} {z : Rn B.k} {y : Rn B.m}

namespace Series
variable {B} (S : B.Series)
open Cells FaceGrowth

/-! ## Joint area in the projected face and normal variables -/

variable [Nontrivial X]

theorem cosine_area (h : G.inside a b) (hv : MeasurableSet V) (ht : MeasurableSet T) :
    B.full.weighted (G.body a b) ((V ∩ B.M) ×ˢ (B.split.project ⁻¹' T)) =
      ∫⁻ u in V, ∫⁻ z in T, S.sheet a b u z ∂volume ∂B.raw := by
  let : IsFiniteMeasure B.raw := B.finite_raw S.nonempty
  rw [B.area_rows h hv ht,S.rows_integral h hv ht]
  exact (lintegral_lintegral_swap (S.sheet_meas h).aemeasurable).symm

theorem presents (h : G.inside a b) :
    Presents B.M B.normalMeasure B.split.project (G.body a b)
      (chartLaw G B.split.project S.atNormal a b) := by
  have he (T : Set (Rn B.k)) (ht : MeasurableSet T) :
      (fun u => ∫⁻ z in T, S.sheet a b u z) =ᵐ[B.normalMeasure]
        fun u => chartLaw G B.split.project S.atNormal a b u T :=
    B.from_raw.ae_le (B.in_piece.mono fun _ hu => S.sheet_face h hu ht)
  have hm (T : Set (Rn B.k)) : Measurable fun u => ∫⁻ z in T, S.sheet a b u z :=
    (S.sheet_meas h).lintegral_prod_right
  refine ⟨B.measurable,fun T ht => (hm T).aemeasurable.congr (he T ht),?_⟩
  intro V hv T ht
  refine Eq.trans ?_ (lintegral_congr_ae (ae_restrict_of_ae (he T ht)))
  apply remove_cosine B.measurable (ht.preimage B.split.project.continuous.measurable) (hm T)
    B.full.cos_meas _ (fun _ hv => S.cosine_area h hv ht) hv
  intro u hu
  refine ⟨?_,ENNReal.ofReal_ne_top⟩
  exact (ENNReal.ofReal_pos.mpr ((B.direction hu).trans_le (le_max_right _ _))).ne'

theorem piece :
    Piece G B.M B.normalMeasure B.split.project S.atNormal := by
  refine ⟨?_,?_,?_,?_,S.good⟩
  · rw [Fintype.card_fin,finrank_euclideanSpace_fin,← B.split.dim]
    omega
  · simpa only [G.first_body] using S.presents (G.positive zero_le_one le_rfl (by norm_num))
  · simpa only [G.second_body] using S.presents (G.positive le_rfl zero_le_one (by norm_num))
  simpa only [G.actual zero_le_one zero_le_one,one_smul] using
    S.presents (G.positive zero_le_one zero_le_one (by norm_num))

end Series

end Band

end Coordinate

end Sections
end Paper
end
