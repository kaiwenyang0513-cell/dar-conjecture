module

public import Paper.TiltFubini
public import Paper.RestrictedSlices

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

/-! ## Area-measure Brunn–Minkowski on each tilted body -/

open Area

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [FiniteDimensional ℝ Y] [BorelSpace Y] in
theorem row_finite (hd : Rounded D) (t : V) : IsFiniteMeasure (C.row H D t) := by
  have := (down Z).finite (C.rounded H hd t).toSolid
  unfold row
  infer_instance

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem row_root (hm : 0 < finrank ℝ Z) (hk : Rounded K) (hl : Rounded L)
    (t : V) : RootOrder (finrank ℝ Z) (C.row H K t) (C.row H L t) (C.row H (K+L) t) := by
  have he := (down Z).zero_bm hm (C.rounded H hk t) (C.rounded H hl t)
  rw [← C.sum H] at he
  exact he.map (C.join_right t).measurable C.B.proj.continuous_of_finiteDimensional.measurable
    (Eventually.of_forall (C.snd t)) (Eventually.of_forall (C.snd t))

theorem joint_root (hm : 0 < finrank ℝ Z) (hk : Rounded K) (hl : Rounded L)
    {c : ℝ≥0∞} (hc : c ≠ ∞) (ho : MeasurableSet O)
    [IsFiniteMeasure ((c • C.joint H K).restrict O)]
    [IsFiniteMeasure ((c • C.joint H L).restrict O)] :
    RootOrder (finrank ℝ Z) ((c • C.joint H K).restrict O) ((c • C.joint H L).restrict O)
      ((c • C.joint H (K+L)).restrict O) := by
  have ht := C.A.proj.continuous_of_finiteDimensional.measurable
  apply Slices.root ht (((C.slices H hk).scale c).restrict ht ho)
    (((C.slices H hl).scale c).restrict ht ho)
    (((C.slices H (hk.add hl)).scale c).restrict ht ho)
  filter_upwards with t
  have := C.row_finite H hk t
  have := C.row_finite H hl t
  exact ((C.row_root H hm hk hl t).scale c hc).restrict ho

end Planes

end Tilted

end Sections
end Paper
end
