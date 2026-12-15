module

public import Paper.SpatialAE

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

/-! ## Joint measurability for reversing the almost-everywhere quantifiers -/

theorem active_set (h : G.inside a b) :
    MeasurableSet {t : X × Rn B.k | t.1 ∈ B.active (a,b,t.2)} := by
  have he : {t : X × Rn B.k | t.1 ∈ B.active (a,b,t.2)} = Prod.fst ⁻¹' B.M ∩
      {t : X × Rn B.k | ‖t.1‖ = 1 ∧ t.2 ∈
        interior (B.split.project '' face (G.body a b) t.1)} :=
    Subset.antisymm (fun _ ht => ⟨ht.1,B.unit ht.1,ht.2.2⟩) (fun _ ht => ⟨ht.1,h,ht.2.2⟩)
  rw [he]
  exact (B.measurable.preimage measurable_fst).inter (FaceBorel.inside (G.window h).toSolid _)

theorem foot_meas (a b : ℝ) :
    Measurable (fun t : X × Rn B.k => B.foot t.1 (a,b,t.2)) :=
  B.full.F.proj.continuous_of_finiteDimensional.measurable.comp
    (B.measurable_lift measurable_fst (measurable_const.prodMk (measurable_const.prodMk
      measurable_snd)))

theorem spatial_meas (a b : ℝ) (i j : Fin B.m) :
    Measurable (fun t : X × Rn B.k => spatialMatrix B t.1 (a,b,t.2) i j) := by
  have hc : Continuous (fun T : Horizontal B.k B.m →L[ℝ] Horizontal B.k B.m =>
      Coef.mat B.frame ((outRight B.k B.m).comp (T.comp (inRight B.k B.m))) i j) :=
    ((Coef.continuous B.frame).comp
      (continuous_const.clm_comp (continuous_id.clm_comp continuous_const))).matrix_elem i j
  exact hc.measurable.comp ((measurable_fderiv ℝ (B.full.grad (G.body a b))).comp (foot_meas a b))

theorem hessian_meas (a b : ℝ) (i j : Fin B.m) :
    Measurable (fun t : X × Rn B.k => (S.atNormal t.1).hessian (a,b,t.2) i j) := by
  have hp : Measurable (fun t : X × Rn B.k => (a,b,t.2)) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_snd)
  have hw : Measurable (fun t : X × Rn B.k => B.split.slope t.1) :=
    B.split.measurable_slope.comp measurable_fst
  exact (S.mass_meas hw hp).inv.mul (S.entry_meas hw hp (powersetCard.ofSingleton i)
    (powersetCard.ofSingleton j))

theorem agreement_meas (h : G.inside a b) :
    MeasurableSet {t : X × Rn B.k | S.Agreement t.1 (a,b,t.2)} := by
  have hm : MeasurableSet {t : X × Rn B.k | (S.atNormal t.1).hessian (a,b,t.2) =
      spatialMatrix B t.1 (a,b,t.2)} := by
    have he : ∀ A D : Matrix (Fin B.m) (Fin B.m) ℝ, A = D ↔ ∀ i j, A i j = D i j :=
      fun _ _ => ⟨by rintro rfl i j; rfl, Matrix.ext⟩
    simp only [he,ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurableSet_eq_fun (S.hessian_meas a b i j) (spatial_meas a b i j)
  simp only [Agreement,imp_iff_not_or,ofPred_or,ofPred_and]
  exact (active_set h).compl.union (((measurableSet_of_differentiableAt ℝ
    (B.full.grad (G.body a b))).preimage (foot_meas a b)).inter hm)

end Series

end Band

end Coordinate

end Sections
end Paper
end
