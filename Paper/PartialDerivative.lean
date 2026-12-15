module

public import Paper.TiltSupports
public import Paper.AlmostJacobian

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

/-! ## The partial derivative of the gradient on a horizontal fiber -/

def block (R : Y →L[ℝ] Y) : V →L[ℝ] V :=
  C.A.proj.toContinuousLinearMap.comp (R.comp C.A.emb.toContinuousLinearMap)

omit [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace V] [BorelSpace V]
    [MeasurableSpace Z] [BorelSpace Z] [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ Z] in
theorem partial_deriv (hd : DifferentiableAt ℝ (H.grad D) (C.join σ q)) :
    HasFDerivAt (C.partialSlope H D q) (C.block (H.hess D (C.join σ q))) σ := by
  have hi : HasFDerivAt (fun v => C.join v q) C.A.emb.toContinuousLinearMap σ :=
    C.A.emb.toContinuousLinearMap.hasFDerivAt.add_const (C.B.emb q)
  have hj := hd.hasFDerivAt.comp σ hi
  exact C.A.proj.toContinuousLinearMap.hasFDerivAt.comp σ hj

theorem partial_ae (hd : Rounded D) :
    ∀ᵐ q : Z ∂volume, ∀ᵐ v : V ∂volume, v ∈ C.domain H D q →
      HasFDerivAt (C.partialSlope H D q) (C.block (H.hess D (C.join v q))) v := by
  have he := C.preserving.quasiMeasurePreserving.ae (H.ae_twice hd)
  rw [Measure.volume_eq_prod] at he
  have hh := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ:=(volume : Measure Z)) (ν:=(volume : Measure V))).quasiMeasurePreserving.ae he)
  filter_upwards [hh] with q hq
  filter_upwards [hq] with v hv
  exact fun hx => C.partial_deriv H (hv hx)

omit [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace V] [BorelSpace V]
    [MeasurableSpace Z] [BorelSpace Z] [FiniteDimensional ℝ X] [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ Z] [FiniteDimensional ℝ Y] in
theorem domain_open (D : Set X) (q : Z) : IsOpen (C.domain H D q) :=
  isOpen_interior.preimage (C.join_left q)

omit [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace V] [BorelSpace V]
    [MeasurableSpace Z] [BorelSpace Z] [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z] in
theorem partial_cont (hd : Rounded D) (q : Z) :
    ContinuousOn (C.partialSlope H D q) (C.domain H D q) :=
  C.A.proj.continuous_of_finiteDimensional.comp_continuousOn
    ((H.grad_continuous hd).comp (C.join_left q).continuousOn (fun _ hx => hx))

end Planes

end Tilted

end Sections
end Paper
end
