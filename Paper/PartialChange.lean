module

public import Paper.PartialDerivative
public import Paper.TiltUniqueness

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

/-! ## The area formula in the v-variable at almost every q -/

open scoped NNReal

omit [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace Z] [BorelSpace Z]
    [FiniteDimensional ℝ Z] in
theorem partial_null (hd : Rounded D) (q : Z) (N : Set V) (hs : N ⊆ C.domain H D q)
    (hn : volume N = 0) : volume (C.partialSlope H D q '' N) = 0 := by
  obtain ⟨a,ha⟩ := hd.padded
  let g := fun v => C.join v q
  let E := fun n : ℕ => N ∩ g ⁻¹' H.patch D n
  have hg : LipschitzWith 1 g := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    simp [g,join,dist_add_right]
  have hh (n) : volume (C.partialSlope H D q '' E n) = 0 := by
    have hi := (H.lipschitz hd.toSolid ha (Nat.cast_nonneg n)).comp
      (hg.lipschitzOnWith (s:=E n)) (fun _ hx => hx.2)
    exact Change.null_lip volume (C.A.proj.toContinuousLinearMap.lipschitzWith.comp_lipschitzOnWith hi)
      (measure_mono_null inter_subset_left hn)
  have he : N ⊆ ⋃ n, E n := by
    intro v hv
    obtain ⟨n,hn'⟩ := exists_nat_gt ‖H.grad D (g v)‖
    exact mem_iUnion.mpr ⟨n,hv,hs hv,hn'⟩
  apply measure_mono_null (image_mono he)
  rw [image_iUnion]
  exact measure_iUnion_null hh

def jac (D : Set X) (y : Y) := ENNReal.ofReal |(C.block (H.hess D y)).det|

theorem partial_area (hd : Rounded D) (f : Y → ℝ≥0∞) :
    ∀ᵐ q : Z ∂volume, q ∈ C.room H D →
      (∫⁻ v in C.domain H D q, C.jac H D (C.join v q) * f (H.globalGrad D (C.join v q))) =
        ∫⁻ t, f (C.join t (C.visible H D t q)) := by
  filter_upwards [C.partial_ae H hd] with q hq
  intro hi
  have he := Change.almost_area volume (C.domain_open H D q).measurableSet
    (C.partial_cont H hd q) hq (C.partial_null H hd q) (C.onto H hd hi) (C.unique H hd hi)
    (fun t => f (C.join t (C.visible H D t q)))
  refine Eq.trans ?_ he
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (C.domain_open H D q).measurableSet] with v hv
  rw [Upper.globalGrad,indicator_of_mem (show C.join v q ∈ H.base D from hv),C.visible_eq H hi,
    ← (C.transfer H hd hv rfl).1]
  rfl

end Planes

end Tilted

end Sections
end Paper
end
