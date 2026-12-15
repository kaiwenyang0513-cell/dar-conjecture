module

public import Paper.PolynomialFaces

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

/-! ## Area disintegration for arbitrary nonnegative integrands -/

def joint (a b : ℝ) := (B.normalMeasure.prod volume).withDensity
  (Function.uncurry (S.sheet a b))

def coordinates (B : Band G) (t : X × X) := (t.1,B.split.project t.2)

def reinsert (B : Band G) (a b : ℝ) (t : X × Rn B.k) := (t.1,B.record t.1 (a,b,t.2))

omit [Nontrivial X] in
theorem coords_meas : Measurable (coordinates B) :=
  measurable_fst.prodMk (B.split.project.continuous.measurable.comp measurable_snd)

omit [Nontrivial X] in
theorem reinsert_meas (a b : ℝ) : Measurable (reinsert B a b) :=
  measurable_fst.prodMk (B.measurable_lift measurable_fst
    (measurable_const.prodMk (measurable_const.prodMk measurable_snd)))

theorem to_joint (h : G.inside a b) :
    ((law (G.body a b)).restrict (B.M ×ˢ univ)).map (coordinates B) = S.joint a b := by
  let : IsFiniteMeasure B.normalMeasure := B.finite_normal S.nonempty
  apply Measure.ext_prod
  intro V T hv ht
  have he : coordinates B ⁻¹' (V ×ˢ T) ∩ (B.M ×ˢ univ) =
      (V ∩ B.M) ×ˢ (B.split.project ⁻¹' T) := by
    ext z
    simp only [mem_inter_iff,mem_preimage,coordinates,mem_prod,mem_univ,and_true]
    tauto
  rw [Measure.map_apply coords_meas (hv.prod ht),Measure.restrict_apply
    (coords_meas (hv.prod ht)),he,(S.presents h).area V hv T ht,joint,
    withDensity_apply _ (hv.prod ht),setLIntegral_prod _ (S.sheet_meas h).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (B.from_raw.ae_le B.in_piece)] with u hu
  exact (S.sheet_face h hu ht).symm

theorem from_joint (h : G.inside a b) :
    (S.joint a b).map (reinsert B a b) = (law (G.body a b)).restrict (B.M ×ˢ univ) := by
  rw [← S.to_joint h,Measure.map_map (reinsert_meas a b) coords_meas]
  refine (Measure.map_congr (g:=id) ?_).trans Measure.map_id
  filter_upwards [ae_restrict_of_ae (Area.supported (G.window h)),
    ae_restrict_mem (B.measurable.prod MeasurableSet.univ)] with t ht hm
  exact Prod.ext rfl (B.record_agrees (p:=(a,b,B.split.project t.2))
    ⟨hm.1,h,t.2,ht.2,rfl⟩ ht.2 rfl)

theorem integrate (h : G.inside a b) {f : X × X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ t in B.M ×ˢ univ, f t ∂law (G.body a b)) =
    ∫⁻ u, ∫⁻ z, S.sheet a b u z * f (u,B.record u (a,b,z)) ∂volume ∂B.normalMeasure := by
  let : IsFiniteMeasure B.normalMeasure := B.finite_normal S.nonempty
  have hm : Measurable (fun t => f (reinsert B a b t)) := hf.comp (reinsert_meas _ _)
  rw [← S.from_joint h,lintegral_map hf (reinsert_meas a b),joint,
    lintegral_withDensity_eq_lintegral_mul _ (S.sheet_meas h) hm,
    lintegral_prod _ ((S.sheet_meas h).mul hm).aemeasurable]
  rfl

end Series

end Band

end Coordinate

end Sections
end Paper
end
