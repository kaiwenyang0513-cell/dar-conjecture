module

public import Paper.MeshTransfer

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

open ConvexVol.Radial Metric SupportSets CutFamily Sections
namespace Area
variable [Nontrivial X] {u x y z : X} {t s a b c r : ℝ}

open Equality
variable {φ : X → ℝ} {σ τ : Measure X}

variable [IsFiniteMeasure σ] [IsFiniteMeasure τ]

namespace Correction
variable {I : Type*} [Fintype I] [Nonempty I] (b : OrthonormalBasis I ℝ X)
omit [Nontrivial X]

/-! ## A fixed simplex of correcting directions -/

def massAt (r : ℝ) (u : X) := ENNReal.ofReal r • Measure.dirac u

instance finite_massAt (r : ℝ) (u : X) : IsFiniteMeasure (massAt r u) :=
  Measure.smul_finite _ ENNReal.ofReal_ne_top

omit [FiniteDimensional ℝ X] [InnerProductSpace ℝ X] in
theorem massAt_int (r : ℝ) (u : X) : Integrable φ (massAt r u) :=
  (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

omit [FiniteDimensional ℝ X] [InnerProductSpace ℝ X] in
theorem massAt_eval (hr : 0 ≤ r) (u : X) (φ : X → ℝ) :
    (∫ v, φ v ∂massAt r u) = r * φ u := by
  rw [massAt,integral_smul_measure,ENNReal.toReal_ofReal hr,smul_eq_mul,integral_dirac]

def total := ∑ i, b i

def last := ‖total b‖⁻¹ • (-total b)

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem nonzero : total b ≠ 0 := by
  classical
  obtain ⟨i⟩ := ‹Nonempty I›
  have he : ⟪total b,b i⟫ = 1 := by simp [total,sum_inner,b.inner_eq_ite]
  intro h
  simp [h] at he

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem last_norm : ‖last b‖ = 1 := by
  rw [last,norm_smul,norm_neg,Real.norm_eq_abs,abs_inv,abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (nonzero b))]

def simplex (p : I → ℝ) (r : ℝ) :=
  (∑ i, massAt (p i) (b i)) + massAt (r * ‖total b‖) (last b)

instance finite_simplex (p : I → ℝ) (r : ℝ) : IsFiniteMeasure (simplex b p r) := by
  unfold simplex
  infer_instance

omit [FiniteDimensional ℝ X] in
theorem simplex_on (p : I → ℝ) (r : ℝ) : OnSphere (simplex b p r) := by
  rw [OnSphere,simplex,ae_add_measure_iff,ae_finsetSum_measure_iff]
  have hm : MeasurableSet {u : X | ‖u‖ = 1} := (isClosed_eq continuous_id.norm continuous_const).measurableSet
  exact ⟨fun i _ => Measure.ae_smul_measure ((ae_dirac_iff hm).mpr (b.norm_eq_one i)) _,
    Measure.ae_smul_measure ((ae_dirac_iff hm).mpr (last_norm b)) _⟩

omit [FiniteDimensional ℝ X] [Nonempty I] in
theorem simplex_eval {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hr : 0 ≤ r) (φ : X → ℝ) :
    (∫ v, φ v ∂simplex b p r) =
      (∑ i, p i * φ (b i)) + (r*‖total b‖) * φ (last b) := by
  rw [simplex,integral_add_measure (integrable_finsetSum_measure.mpr
    (fun i _ => massAt_int (p i) (b i))) (massAt_int _ _),integral_finsetSum_measure
      (fun i _ => massAt_int _ _),massAt_eval (mul_nonneg hr (norm_nonneg _))]
  simp_rw [massAt_eval (hp _)]

end Correction

end Area

end Paper
end
