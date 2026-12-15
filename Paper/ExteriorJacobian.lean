module

public import Paper.BlockQuadratic
public import Paper.TiltFubini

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

/-! ## The measure of a simple form in adapted coordinates -/

open Tilted

theorem simple_formula (hp : p ≤ Fintype.card I) {ω : Idx I p → ℝ} (hω : Simple ω) :
    ∃ E : Submodule ℝ Y, finrank ℝ E = p ∧ ∃ c : ℝ≥0∞, c ≠ ∞ ∧
    ∀ D, Rounded D → H.scalar b D ω = c • (Planes.along E).joint H D := by
  obtain ⟨E,hE,c,hc,he⟩ := adapt b hp hω
  refine ⟨E,hE,ENNReal.ofReal c,ENNReal.ofReal_ne_top,fun D hd => ?_⟩
  let C := Planes.along E
  have hs := H.density_psd b hd MeasurableSet.univ p
  rw [pull,preimage_univ,inter_univ] at hs
  have hu : (fun x => ENNReal.ofReal (Compound.eval (H.density b D p x) ω))
      =ᵐ[volume.restrict (H.base D)] ENNReal.ofReal c • C.jac H D := by
    filter_upwards [hs] with x hx
    have ht := eval_nonneg hx ω
    have hj : Compound.eval (H.density b D p x) ω = c * (C.block (H.hess D x)).det :=
      he (H.hess D x)
    rw [Pi.smul_apply,smul_eq_mul,Planes.jac,← ENNReal.ofReal_mul hc,
      ← abs_of_nonneg ht,hj,abs_mul,abs_of_nonneg hc]
  rw [scalar,withDensity_congr_ae hu,withDensity_smul' _ _ ENNReal.ofReal_ne_top,
    Measure.map_smul _ (H.global_measurable hd).aemeasurable,Planes.joint]

end Upper

end Sections
end Paper
end
