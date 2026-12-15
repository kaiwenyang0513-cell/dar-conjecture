module

public import Paper.SectionHypotheses
public import Paper.RootDensities
public import Paper.PositiveFields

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

/-! ## Scalar measures obtained by evaluating the exterior powers -/

open Area

def scalar (D : Set X) (ω : Idx I p → ℝ) : Measure Y :=
  ((volume.restrict (H.base D)).withDensity fun x =>
    ENNReal.ofReal (Compound.eval (H.density b D p x) ω)).map (H.globalGrad D)

theorem scalar_apply (hd : Rounded D) (ω : Idx I p → ℝ) (ho : MeasurableSet O) :
    H.scalar b D ω O = ∫⁻ x in H.pull D O, ENNReal.ofReal
      (Compound.eval (H.density b D p x) ω) := by
  have he : H.globalGrad D ⁻¹' O ∩ H.base D = H.pull D O := by
    ext y
    by_cases hy : y ∈ H.base D <;> simp [globalGrad,pull,hy]
  rw [scalar,Measure.map_apply (H.global_measurable hd) ho,withDensity_apply _
    (H.global_measurable hd ho),Measure.restrict_restrict (H.global_measurable hd ho),he]

theorem scalar_test (hd : Rounded D) (ω : Idx I p → ℝ) (ho : MeasurableSet O)
    (hO : Bornology.IsBounded O) :
    H.scalar b D ω O = ENNReal.ofReal (Compound.eval (H.sectionMatrix b D p O) ω) := by
  rw [H.scalar_apply b hd ω ho,H.test b hd ho hO ω,ofReal_integral_eq_lintegral_ofReal
    ((H.entries b hd ho hO p).test ω) ((H.density_psd b hd ho p).mono fun _ hx => eval_nonneg hx ω)]

theorem scalar_finite (hd : Rounded D) (ω : Idx I p → ℝ) (ho : MeasurableSet O)
    (hO : Bornology.IsBounded O) : IsFiniteMeasure ((H.scalar b D ω).restrict O) :=
  isFiniteMeasure_restrict.mpr (by rw [H.scalar_test b hd ω ho hO]; exact ENNReal.ofReal_ne_top)

variable {ν : Measure Y} {A : Y → Matrix (Idx I p) (Idx I p) ℝ}

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem eval_meas {Z : Type*} [MeasurableSpace Z] {R : Type*} [Fintype R] {A : Z → Matrix R R ℝ}
    (ha : ∀ i j, Measurable fun z => A z i j) (ω : R → ℝ) :
    Measurable fun z => Compound.eval (A z) ω := by
  simp only [Compound.eval,dotProduct,mulVec]
  fun_prop

theorem scalar_field (hd : Rounded D) (ω : Idx I p → ℝ) (ho : MeasurableSet O)
    (hO : Bornology.IsBounded O) (ha : Field ν O (H.sectionMatrix b D p) A) :
    0 ≤ᵐ[ν.restrict O] (fun y => Compound.eval (A y) ω) ∧
    (H.scalar b D ω).restrict O = (ν.restrict O).withDensity
      (fun y => ENNReal.ofReal (Compound.eval (A y) ω)) := by
  have hp := ha.positive ho (fun _ ht hm => H.matrix_positive b hd hm (hO.subset ht) p)
  have hn : ∀ᵐ z ∂ν.restrict O, 0 ≤ Compound.eval (A z) ω :=
    hp.mono fun _ hx => eval_nonneg hx ω
  refine ⟨hn,?_⟩
  ext T ht
  rw [Measure.restrict_apply ht,H.scalar_test b hd ω (ht.inter ho) (hO.subset inter_subset_right),
    ha.test inter_subset_right (ht.inter ho),withDensity_apply _ ht,←
    ofReal_integral_eq_lintegral_ofReal ((ha.entries.test ω).integrableOn.integrableOn)
      (ae_restrict_of_ae hn),Measure.restrict_restrict ht]

end Upper

end Sections
end Paper
end
