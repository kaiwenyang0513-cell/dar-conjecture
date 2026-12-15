module

public import Paper.TiltIntegration
public import Paper.JointRoots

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

namespace Tilted
variable {V Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    {q w : Z} {τ σ : V} {O : Set Y}

namespace Planes
variable (C : Planes Y V Z) (H : Upper X Y)
omit [MeasurableSpace X] [BorelSpace X]

/-! ## The tilt formula for the joint measure -/

open Area

theorem test_meas (hd : Rounded D) {f : Y → ℝ≥0∞} (hf : Measurable f) :
    Measurable (Function.uncurry fun t q => f (C.join t (C.visible H D t q))) :=
  hf.comp (C.join_cont.measurable.comp (measurable_fst.prodMk (C.visible_meas H hd)))

theorem integrate (hd : Rounded D) {f : Y → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ w, f w ∂C.joint H D) = ∫⁻ t, ∫⁻ w, f w ∂C.row H D t := by
  rw [C.by_columns H hd hf]
  simp_rw [C.by_rows H hd hf]
  rw [lintegral_lintegral_swap (C.test_meas H hd hf).aemeasurable,
    ← lintegral_indicator (show MeasurableSet (C.room H D) from isOpen_interior.measurableSet)]
  apply lintegral_congr_ae
  filter_upwards [C.partial_area H hd f] with q hq
  by_cases he : q ∈ C.room H D
  · rw [indicator_of_mem he,hq he]
  have hz : C.domain H D q = ∅ := by
    apply eq_empty_of_forall_notMem
    intro v hv
    have hh := C.base_subset H (show C.join v q ∈ H.base D from hv)
    exact he (by rwa [C.snd] at hh)
  rw [indicator_of_notMem he,hz,setLIntegral_empty]

theorem slices (hd : Rounded D) :
    Slices C.A.proj volume (C.joint H D) (C.row H D) := by
  have hm := C.A.proj.continuous_of_finiteDimensional.measurable
  constructor
  · intro f hf
    simp_rw [C.by_rows H hd hf]
    exact (C.test_meas H hd hf).lintegral_prod_right
  intro f hf A ha
  rw [← lintegral_indicator (hm ha),C.integrate H hd (hf.indicator (hm ha)),
    ← lintegral_indicator ha]
  apply lintegral_congr
  intro t
  rw [C.by_rows H hd (hf.indicator (hm ha))]
  by_cases ht : t ∈ A
  · rw [indicator_of_mem ht,C.by_rows H hd hf]
    apply lintegral_congr
    intro q
    rw [indicator_of_mem (show C.join t (C.visible H D t q) ∈ C.A.proj ⁻¹' A by
      rwa [mem_preimage,C.fst])]
  rw [indicator_of_notMem ht]
  have hh (q) : C.join t (C.visible H D t q) ∉ C.A.proj ⁻¹' A := by
    rwa [mem_preimage,C.fst]
  simp only [indicator_of_notMem (hh _),lintegral_zero]

end Planes

end Tilted

end Sections
end Paper
end
