module

public import Paper.CommonAverages

public import Mathlib.MeasureTheory.SpecificCodomains.Pi

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

open ConvexVol.Radial Metric SupportSets CutFamily
open scoped ContDiff
open Sections Sections.SmoothBody Matrix Module
open scoped Matrix.Norms.Operator MatrixOrder

open Equality Sections.Windows
namespace Sweep
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {K L D : Set Y} {a b c d s t r T M : ℝ} {u v w x y z : Y}
    {P Z : ℕ → Set Y} {q : ℕ → Y} {τ : ℕ → ℝ}

open Compound
variable [Nontrivial Y] {J : Type*} [LinearOrder J] [Fintype J] (e : OrthonormalBasis J ℝ Y)
    {p : ℕ} {β : Y → Idx J p → ℝ}

variable [MeasurableSpace Y] [BorelSpace Y] {f : ℝ → ℝ≥0∞}

open Bochner Bochner.Field Bochner.Minimum Quadratic
variable {S U : Set Y} {φ : Y → ℝ} {w : Total J} {γ : ℕ → Y → Idx J p → ℝ}

open Blur
variable {n : ℕ} {δ : ℝ} {b₀ : Idx J p → ℝ}

/-! ## All shifts are linear tests on a single finite list of data -/

abbrev Data (I : Type*) := ℝ × (I → ℝ) × (I → I → ℝ)

section
variable {I : Type*} [Fintype I]

def differenceMap (b : I → ℝ) : Data I →L[ℝ] (I → ℝ) := LinearMap.toContinuousLinearMap {
  toFun z := z.2.1 - (Matrix.of z.2.2) *ᵥ b
  map_add' := by
    intro z w
    change z.2.1+w.2.1 - (Matrix.of z.2.2+Matrix.of w.2.2) *ᵥ b = _
    rw [add_mulVec]
    abel
  map_smul' := by
    intro t z
    change t • z.2.1 - (t • Matrix.of z.2.2) *ᵥ b = t • _
    rw [smul_mulVec,smul_sub] }

def energyMap (b : I → ℝ) : Data I →L[ℝ] ℝ := LinearMap.toContinuousLinearMap {
  toFun z := z.1 - 2 * (z.2.1 ⬝ᵥ b) + ((Matrix.of z.2.2) *ᵥ b ⬝ᵥ b)
  map_add' := by
    intro z w
    change z.1+w.1 - 2 * ((z.2.1+w.2.1) ⬝ᵥ b) +
      ((Matrix.of z.2.2+Matrix.of w.2.2) *ᵥ b ⬝ᵥ b) = _
    rw [add_mulVec,add_dotProduct,add_dotProduct]
    ring
  map_smul' := by
    intro t z
    change t*z.1 - 2 * ((t • z.2.1) ⬝ᵥ b) + ((t • Matrix.of z.2.2) *ᵥ b ⬝ᵥ b) = t * _
    rw [smul_mulVec,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
    ring }

end

def data (K L : Set Y) (T : ℝ) (β : Y → Idx J p → ℝ) : Y → Data (Idx J p) :=
  (region K L T).indicator fun y => ((expense e K L β y).toReal,β y,
    fun i j => tensor e K L p y i j)

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem data_difference (β : Y → Idx J p → ℝ) (b : Idx J p → ℝ) (hx : x ∈ region K L T) :
    differenceMap b (data e K L T β x) = residual e K L T β b x := by
  rw [data,indicator_of_mem hx,residual,Pi.sub_apply,constant_at _ _ hx]
  rfl

variable {e}

theorem Solution.data_energy (h : Solution e K L T β) (b : Idx J p → ℝ)
    (hx : x ∈ region K L T) (hr : RegularAt e K L β x) :
    energyMap b (data e K L T β x) = errorEnergy e K L T β b x := by
  rw [(h.shifted hx hr b).2,data,indicator_of_mem hx,constant_at _ _ hx,
    value,indicator_of_mem hx]
  rfl

theorem Solution.data_mem (h : Solution e K L T β) : Integrable (data e K L T β) volume := by
  have := h.tube.finite
  have hm := h.tube.opened.measurableSet
  obtain ⟨_,_,_,hc⟩ := h.controls
  obtain ⟨C,hC⟩ := (hc.bounded e hm Subset.rfl p).bound
  have hl := h.value_mem
  rw [value,integrable_indicator_iff hm] at hl
  rw [data,integrable_indicator_iff hm]
  refine hl.prodMk (((h.square.restrict _).integrable (by norm_num)).prodMk ?_)
  exact integrable_pi_iff.mpr fun i => integrable_pi_iff.mpr fun j =>
    Integrable.of_bound (tensor_meas e K L i j).aestronglyMeasurable C
      (hC.mono fun _ hh => hh i j)

end Sweep
end Paper
end
