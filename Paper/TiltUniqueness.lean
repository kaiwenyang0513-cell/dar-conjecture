module

public import Paper.TiltVariations
public import Paper.TiltContinuity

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

/-! ## Almost sure uniqueness of the maximizing horizontal coordinate -/

omit [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace Z] [BorelSpace Z] in
theorem unique (hd : Rounded D) (hq : q ∈ C.room H D) :
    ∀ᵐ t : V ∂volume, ∀ v ∈ C.domain H D q, ∀ v' ∈ C.domain H D q,
      C.partialSlope H D q v = t → C.partialSlope H D q v' = t → v = v' := by
  obtain ⟨_,hh⟩ := C.top_lip H hd hq
  filter_upwards [hh.ae_differentiableAt (μ:=volume)] with t ht
  intro v hv w hw he he'
  have h := (C.maximizing H hd hv he ht).symm.trans (C.maximizing H hd hw he' ht)
  exact (InnerProductSpace.toDual ℝ V).injective h

def visible (D : Set X) (t : V) :=
  (down Z).globalGrad (C.body H D t)

omit [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace V] [BorelSpace V]
    [MeasurableSpace Z] [BorelSpace Z] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ V] in
theorem visible_eq (hq : q ∈ C.room H D) (t : V) :
    C.visible H D t q = C.remaining H D t q := by
  rw [visible,Upper.globalGrad,C.base H,indicator_of_mem hq,remaining]

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem visible_meas (hd : Rounded D) : Measurable (Function.uncurry (C.visible H D)) := by
  refine measurable_uncurry_of_continuous_of_measurable (u:=C.visible H D) ?_ (fun t =>
    (down Z).global_measurable (C.rounded H hd t))
  intro q
  by_cases hq : q ∈ C.room H D
  · simp_rw [C.visible_eq H hq]
    exact C.tilt_cont H hd hq
  simp only [visible,Upper.globalGrad,C.base H,indicator_of_notMem hq,continuous_const]

end Planes

end Tilted

end Sections
end Paper
end
