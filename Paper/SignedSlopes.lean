module

public import Paper.BoundedSlopes
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym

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

/-! ## Signed pushforwards on a bounded Borel set of labels -/

def globalGrad (D : Set X) := (H.base D).indicator (H.grad D)

theorem global_measurable (hd : Rounded D) : Measurable (H.globalGrad D) := by
  intro T ht
  have he : H.globalGrad D ⁻¹' T = H.pull D T ∪
      (H.base D)ᶜ ∩ (fun _ : Y => (0:Y)) ⁻¹' T := by
    ext y
    by_cases hy : y ∈ H.base D <;> simp [globalGrad,pull,hy]
  rw [he]
  exact (H.pull_measurable hd ht).union
    (isOpen_interior.measurableSet.compl.inter (measurable_const ht))

def signed (D : Set X) (O : Set Y) (i j : Idx I p) : SignedMeasure Y :=
  ((volume.restrict (H.pull D O)).withDensityᵥ (fun x => H.density b D p x i j)).map
    (H.globalGrad D)

theorem signed_apply (hd : Rounded D) (ho : MeasurableSet O) (hO : Bornology.IsBounded O)
    (i j : Idx I p) {T : Set Y} (ht : MeasurableSet T) :
    H.signed b D O i j T = H.sectionMatrix b D p (T ∩ O) i j := by
  have he : H.globalGrad D ⁻¹' T ∩ H.pull D O = H.pull D (T ∩ O) := by
    ext y
    by_cases hy : y ∈ H.base D <;> simp [globalGrad,pull,hy]
  rw [signed,VectorMeasure.map_apply _ (H.global_measurable hd) ht,
    withDensityᵥ_apply (H.entries b hd ho hO p i j) (H.global_measurable hd ht),
    Measure.restrict_restrict (H.global_measurable hd ht),he]
  rfl

theorem signed_ac (hd : Rounded D) (ho : MeasurableSet O) (hO : Bornology.IsBounded O)
    (i j : Idx I p) {ν : Measure Y}
    (hc : ∀ T ⊆ O, MeasurableSet T → ν T = 0 → H.measure D T = 0) :
    H.signed b D O i j ≪ᵥ ν.toENNRealVectorMeasure := by
  apply VectorMeasure.AbsolutelyContinuous.mk
  intro T ht hz
  rw [Measure.toENNRealVectorMeasure_apply,ite_eq_left ht] at hz
  have he := hc (T ∩ O) inter_subset_right (ht.inter ho) (measure_mono_null inter_subset_left hz)
  rw [H.apply hd (ht.inter ho)] at he
  rw [H.signed_apply b hd ho hO i j ht,sectionMatrix,Matrix.of_apply,
    Measure.restrict_eq_zero.mpr he,integral_zero_measure]

theorem entry_density (hd : Rounded D) (ho : MeasurableSet O) (hO : Bornology.IsBounded O)
    (i j : Idx I p) {ν : Measure Y} [SigmaFinite ν]
    (hc : ∀ T ⊆ O, MeasurableSet T → ν T = 0 → H.measure D T = 0) :
    ∃ f : Y → ℝ, Measurable f ∧ Integrable f ν ∧
      ∀ T ⊆ O, MeasurableSet T → (∫ w in T, f w ∂ν) = H.sectionMatrix b D p T i j := by
  let σ := H.signed b D O i j
  refine ⟨σ.rnDeriv ν,σ.measurable_rnDeriv ν,σ.integrable_rnDeriv ν,?_⟩
  intro T hs ht
  rw [← withDensityᵥ_apply (σ.integrable_rnDeriv ν) ht,
    σ.withDensityᵥ_rnDeriv_eq ν (H.signed_ac b hd ho hO i j hc),
    H.signed_apply b hd ho hO i j ht,inter_eq_left.mpr hs]

end Upper

end Sections
end Paper
end
