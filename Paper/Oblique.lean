module

public import Paper.LinearJacobian
public import Paper.Minimum
public import Paper.Stability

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

namespace Oblique

/-! ## Product structure at the prescribed origin

No orthogonality is assumed. We keep the same Haar normalization for
all four images of a fixed addition map. -/

section Product

variable {Y Z : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [MeasurableSpace Y] [MeasurableSpace Z] [BorelSpace Y] [BorelSpace Z]
    [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Z]

def jacobian (μ : Measure X) [μ.IsAddHaarMeasure] (ν : Measure Y) [ν.IsAddHaarMeasure]
    (ρ : Measure Z) [ρ.IsAddHaarMeasure] (e : (Y × Z) ≃L[ℝ] X) :=
  (Coordinates.factor μ (ν.prod ρ) e.symm).toReal

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem jacobian_pos (μ : Measure X) [μ.IsAddHaarMeasure] (ν : Measure Y) [ν.IsAddHaarMeasure]
    (ρ : Measure Z) [ρ.IsAddHaarMeasure] (e : (Y × Z) ≃L[ℝ] X) :
    0 < jacobian μ ν ρ e :=
  Coordinates.positive _ _ _

omit [FiniteDimensional ℝ X] in
theorem product_integral (μ : Measure X) [μ.IsAddHaarMeasure] (ν : Measure Y) [ν.IsAddHaarMeasure]
    (ρ : Measure Z) [ρ.IsAddHaarMeasure] (e : (Y × Z) ≃L[ℝ] X)
    (A : Set Y) (B : Set Z) (f : Y → ℝ) (g : Z → ℝ) (h : X → ℝ)
    (he : ∀ u v, h (e (u,v)) = f u * g v) :
    ∫ x in e '' (A ×ˢ B), h x ∂μ =
      jacobian μ ν ρ e * ((∫ u in A, f u ∂ν) * (∫ v in B, g v ∂ρ)) := by
  have hp : MeasurePreserving e (Coordinates.factor μ (ν.prod ρ) e.symm • ν.prod ρ) μ :=
    MeasurePreserving.symm e.symm.toHomeomorph.toMeasurableEquiv
      (Coordinates.preserving μ (ν.prod ρ) e.symm)
  have h' : (fun z => h (e z)) = fun z => f z.1 * g z.2 := funext fun z => he z.1 z.2
  rw [hp.setIntegral_image_emb e.toHomeomorph.toMeasurableEquiv.measurableEmbedding,
    Measure.restrict_smul,integral_smul_measure,smul_eq_mul,h',setIntegral_prod_mul]
  rfl

omit [FiniteDimensional ℝ X] in
theorem mass_product (μ : Measure X) [μ.IsAddHaarMeasure] (ν : Measure Y) [ν.IsAddHaarMeasure]
    (ρ : Measure Z) [ρ.IsAddHaarMeasure] (e : (Y × Z) ≃L[ℝ] X)
    (A : Set Y) (B : Set Z) {x : X} {u : Y} {v : Z}
    (he : ∀ y z, ⟪x,e (y,z)⟫ = ⟪u,y⟫ + ⟪v,z⟫) :
    Tilt.mass μ (e '' (A ×ˢ B)) x = jacobian μ ν ρ e * (Tilt.mass ν A u * Tilt.mass ρ B v) := by
  exact product_integral μ ν ρ e A B (fun y => Real.exp ⟪u,y⟫) (fun z => Real.exp ⟪v,z⟫)
    (fun w => Real.exp ⟪x,w⟫) fun y z => by rw [he,Real.exp_add]

omit [FiniteDimensional ℝ X] in
theorem volume_product (μ : Measure X) [μ.IsAddHaarMeasure] (ν : Measure Y) [ν.IsAddHaarMeasure]
    (ρ : Measure Z) [ρ.IsAddHaarMeasure] (e : (Y × Z) ≃L[ℝ] X) (A : Set Y) (B : Set Z) :
    μ.real (e '' (A ×ˢ B)) = jacobian μ ν ρ e * (ν.real A * ρ.real B) := by
  simpa only [setIntegral_const,smul_eq_mul,mul_one] using
    product_integral μ ν ρ e A B (fun _ => 1) (fun _ => 1) (fun _ => 1) (by simp)

/-- Multiplicativity of the exponential minimum under an arbitrary
linear identification of a product with the ambient vector space. -/
theorem psi_product (μ : Measure X) [μ.IsAddHaarMeasure] (ν : Measure Y) [ν.IsAddHaarMeasure]
    (ρ : Measure Z) [ρ.IsAddHaarMeasure] (e : (Y × Z) ≃L[ℝ] X)
    {A : Set Y} {B : Set Z} (ha : Window A) (hb : Window B) :
    psi μ (e '' (A ×ˢ B)) = jacobian μ ν ρ e * (psi ν A * psi ρ B) := by
  apply le_antisymm
  · obtain ⟨u,hu⟩ := attained ν ha
    obtain ⟨v,hv⟩ := attained ρ hb
    let L := ((innerSL ℝ u).coprod (innerSL ℝ v)).comp e.symm.toContinuousLinearMap
    let x := (InnerProductSpace.toDual ℝ X).symm L
    have he : ∀ y z, ⟪x,e (y,z)⟫ = ⟪u,y⟫ + ⟪v,z⟫ := by
      intro y z
      change ⟪(InnerProductSpace.toDual ℝ X).symm L,e (y,z)⟫ = _
      rw [InnerProductSpace.toDual_symm_apply]
      change ((innerSL ℝ u).coprod (innerSL ℝ v)) (e.symm (e (y,z))) = _
      rw [e.symm_apply_apply]
      rfl
    exact (le_tilt μ _ x).trans_eq ((mass_product μ ν ρ e A B he).trans (by rw [hu,hv]))
  apply le_ciInf
  intro x
  let L := (innerSL ℝ x).comp e.toContinuousLinearMap
  let u := (InnerProductSpace.toDual ℝ Y).symm (L.comp (ContinuousLinearMap.inl ℝ Y Z))
  let v := (InnerProductSpace.toDual ℝ Z).symm (L.comp (ContinuousLinearMap.inr ℝ Y Z))
  have he : ∀ y z, ⟪x,e (y,z)⟫ = ⟪u,y⟫ + ⟪v,z⟫ := by
    intro y z
    unfold u v
    rw [InnerProductSpace.toDual_symm_apply,InnerProductSpace.toDual_symm_apply]
    change L (y,z) = L (y,0) + L (0,z)
    rw [← map_add];simp
  apply le_trans _ (mass_product μ ν ρ e A B he).ge
  exact mul_le_mul_of_nonneg_left (mul_le_mul (le_tilt ν A u) (le_tilt ρ B v)
    (Tilt.nonneg _ _) ((Tilt.nonneg ν A).trans (le_tilt _ _ _))) (jacobian_pos μ ν ρ e).le

end Product

end Oblique

end Paper
end
