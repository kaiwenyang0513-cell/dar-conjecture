module

public import Paper.SphericalGrowth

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

open Area FaceGrowth
variable [Nontrivial X] {p : ℕ} {t : ℝ}

open Matrix
open scoped MatrixOrder
variable {I : Type*} [LinearOrder I] [Fintype I] (c : OrthonormalBasis I ℝ X)

/-! ## Only the restriction of an ambient form to the unit tangent plane contributes -/

omit [Nontrivial X] [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem tangent_idempotent (hu : ‖u‖ = 1) (v : X) :
    tangentProj u (tangentProj u v) = tangentProj u v := by
  rw [tangent_apply u (tangentProj u v),tangent_orthogonal hu,zero_smul,sub_zero]

omit [MeasurableSpace X] [BorelSpace X] in
theorem shape_tangent (D : Set X) (hu : ‖u‖ = 1) (x : X) :
    Coef.mat c (shape D u x) * Coef.mat c (tangentProj u) = Coef.mat c (shape D u x) := by
  apply Matrix.mulVec_injective
  funext v
  obtain ⟨z,hz⟩ := c.repr.surjective (toLp 2 v)
  have he : v = (c.repr z).ofLp := by rw [hz]
  rw [he,← mulVec_mulVec,Coef.mul,Coef.mul,Coef.mul]
  simp only [shape,ContinuousLinearMap.comp_apply,tangent_idempotent hu]

omit [MeasurableSpace X] [BorelSpace X] in
theorem ambient_energy (hu : ‖u‖ = 1) (hp : (Coef.mat c (shape D u x)).PosSemidef)
    (v : Idx I p → ℝ) :
    energy (Coef.mat c (shape D u x)) (Compound.lift p (Coef.mat c (tangentProj u)) *ᵥ v) =
    energy (Coef.mat c (shape D u x)) v := by
  have he := shape_tangent c D hu x
  have ht := congrArg Matrix.transpose he
  rw [Matrix.transpose_mul,hp.isHermitian.isSymm.eq] at ht
  rw [← energy_congruence,ht,he]

theorem normal_shape (G : Generators K L) (h : G.inside a b) :
    ∀ᵐ z ∂law (G.body a b), DifferentiableAt ℝ (Gauge.normal (G.body a b)) z.2 ∧
      (Coef.mat c (shape (G.body a b) z.1 z.2)).PosSemidef := by
  obtain ⟨B,_,hU⟩ := partition G
  obtain ⟨r,hr⟩ := G.padded h
  filter_upwards [ae_all_iff.mpr fun i => (B i).full.almost_shape c (G.window h) hr,
    Area.supported (G.window h)] with z hz hm
  obtain ⟨i,hi⟩ := mem_iUnion.mp (show z.1 ∈ ⋃ i, (B i).M from
    hU.symm ▸ mem_sphere_zero_iff_norm.mpr hm.1)
  exact hz i ((B i).direction hi)

theorem extension_independence (G : Generators K L) (h : G.inside a b)
    {α β : X → Idx I p → ℝ} (he : ∀ u, ‖u‖ = 1 →
      Compound.lift p (Coef.mat c (tangentProj u)) *ᵥ α u =
      Compound.lift p (Coef.mat c (tangentProj u)) *ᵥ β u) :
    spherical c K L (G.body a b) γ α = spherical c K L (G.body a b) γ β := by
  apply lintegral_congr_ae
  filter_upwards [normal_shape c G h,Area.supported (G.window h)] with z hz hu
  by_cases hx : z.2 ∈ interior L
  · rw [density,density,indicator_of_mem hx,indicator_of_mem hx,
      ← ambient_energy c hu.1 hz.2 (α z.1),he z.1 hu.1,ambient_energy c hu.1 hz.2]
  rw [density,density,indicator_of_notMem hx,indicator_of_notMem hx]

end Coordinate

end Sections
end Paper
end
