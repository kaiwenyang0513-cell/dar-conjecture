module

public import Paper.TensorTests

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

open Bochner Bochner.Field Bochner.Minimum DeRham Quadratic
variable {S U : Set Y} {φ : Y → ℝ} {w : Total J} {γ : ℕ → Y → Idx J p → ℝ}

/-! ## Pullbacks of constant forms, extended by zero outside the sweep -/

def constantPull (K L : Set Y) (T : ℝ) (v : Idx J p → ℝ) :=
  (region K L T).indicator (fun y => tensor e K L p y *ᵥ v)

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem constant_at (v : Idx J p → ℝ) (hy : y ∈ region K L T) :
    constantPull e K L T v y = tensor e K L p y *ᵥ v :=
  indicator_of_mem hy _

omit [Nontrivial Y] in
theorem Tube.finite (h : Tube K L T) :
    IsFiniteMeasure (volume.restrict (region K L T)) :=
  isFiniteMeasure_restrict.mpr (((measure_mono (show region K L T ⊆ L from
    fun _ hy => interior_subset hy.1.1)).trans_lt h.second.compact.measure_lt_top).ne)

namespace Control
variable (h : Control K L T a c M)
include h

theorem constant_ae (v : Idx J p → ℝ) :
    constantPull e K L T v =ᵐ[volume.restrict (region K L T)]
      fun y => (tensor e K L p y)ᵀ *ᵥ v := by
  filter_upwards [h.tensor_positive e p,ae_restrict_mem h.toTube.opened.measurableSet] with y hh hy
  rw [constant_at e v hy,isHermitian_iff_isSymm.mp hh.isHermitian]

theorem constant_mem (v : Idx J p → ℝ) : MemLp (constantPull e K L T v) 2 volume := by
  have := h.toTube.finite
  have hm := h.toTube.opened.measurableSet
  have hh := ((h.bounded e hm Subset.rfl p).pull_mem v).ae_eq (h.constant_ae e v).symm
  have hv := (memLp_indicator_iff_restrict hm.nullMeasurableSet).mpr hh
  rwa [constantPull,Set.indicator_indicator,inter_self] at hv

end Control

end Sweep
end Paper
end
