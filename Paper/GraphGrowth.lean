module

public import Paper.EnergyOnRows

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

variable [Nontrivial X]
open Area

/-! ## From the graph integrand to the tests of Proposition 6.1 -/

variable {t : ℝ} {w : X → ℝ≥0∞} {α : X → B.form j}

theorem reduce_integral (hw : Measurable w) (hf : ∀ u, w u ≠ ∞)
    (ha : Measurable α) (hγ : 0 < γ) (ht : t ∈ Ico (0:ℝ) 1) :
    let g := Piece.output G B.split.project S.atNormal w (fun u => B.reduce u (α u)) γ t
    AEMeasurable g B.normalMeasure ∧
    B.integral (G.body (γ*(1-t)) t) w α = ∫⁻ u, g u ∂B.normalMeasure := by
  intro g
  let a := γ*(1-t)
  have hx : 0 < a := mul_pos hγ (sub_pos.mpr ht.2)
  have h := G.positive hx.le ht.1 (add_pos_of_pos_of_nonneg hx ht.1)
  let f := B.integrand (G.body a t) w α
  let J := fun u => ∫⁻ z, S.sheet a t u z * f (u,B.record u (a,t,z))
  have hm : Measurable f := B.integrand_meas _ hw ha
  have hJ : Measurable J :=
    ((S.sheet_meas h).mul (hm.comp (reinsert_meas a t))).lintegral_prod_right'
  let : IsFiniteMeasure B.normalMeasure := B.finite_normal S.nonempty
  have he : ∀ᵐ u ∂B.normalMeasure, ∀ᵐ z ∂volume, S.Agreement u (a,t,z) :=
    (Measure.ae_ae_comm (p:=fun u z => S.Agreement u (a,t,z)) (S.agreement_meas h)).mpr
      (S.joint_equality h)
  have hg : J =ᵐ[B.normalMeasure] g := by
    filter_upwards [he,S.good,B.from_raw.ae_le B.in_piece] with u hu hd hm
    exact (S.contact_integral h hm w (hf u) α).trans
      (congrArg (w u * ·) (S.inner_integral h hm hd.2 hu (α u)))
  exact ⟨hJ.aemeasurable.congr hg,(S.integrate h hm).trans (lintegral_congr_ae hg)⟩

include S in
theorem represent (hw : Measurable w) (hf : ∀ u, w u ≠ ∞)
    (ha : Measurable α) :
    ∃ W : ∀ u : X, Option (SectionTest K L u j), ∀ γ t : ℝ, 0 < γ → t ∈ Ico (0:ℝ) 1 →
      (∫⁻ u, portion γ t (W u) ∂common K L (K+L)) = B.integral (G.body (γ*(1-t)) t) w α := by
  let : IsFiniteMeasure B.normalMeasure := B.finite_normal S.nonempty
  obtain ⟨W,hW⟩ := (S.piece).represent w (fun u => B.reduce u (α u))
  refine ⟨W,fun γ t hγ ht => ?_⟩
  obtain ⟨hg,he⟩ := S.reduce_integral hw hf ha hγ ht
  exact (hW γ t hγ ht hg).trans he.symm

end Series

end Band

end Coordinate

end Sections
end Paper
end
