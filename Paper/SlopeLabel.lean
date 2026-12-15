module

public import Paper.SectionSlope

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

namespace Coordinate
open WithLp Compound DirectionsLemma
variable {k m n : ℕ} {v : Fin k → X} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y]

open Module
variable {G : Generators K L} {C : Split X k m}

namespace Band
variable (B : Band G)

/-! ## The slope is a Borel label on each band -/

omit [BorelSpace X]

theorem unit (hu : u ∈ B.M) : ‖u‖ = 1 := (B.sub hu).1.1

theorem direction (hu : u ∈ B.M) : 0 < ⟪u,B.split.e⟫ :=
  (by norm_num : (0:ℝ) < 1/2).trans (B.sub hu).2.1

theorem axes (hu : u ∈ B.M) : Nonempty (G.Axes u B.split.project) := (B.sub hu).1.2

theorem samples (hu : u ∈ B.M) (i : Fin (B.k+2)) :
    B.base.val i ∈ G.region u B.split.project := (B.sub hu).2.2 i

theorem injective : InjOn B.split.slope B.M := by
  intro u hu w hw he
  obtain ⟨A⟩ := B.axes hu
  obtain ⟨D⟩ := B.axes hw
  let p := B.base.val 0
  have hi : G.inside p.1 p.2.1 := (B.samples hu 0).1
  have hx := B.split.prescribed_point (p:=p) hi A (interior_subset (B.samples hu 0).2)
  have hy := B.split.prescribed_point (p:=p) hi D (interior_subset (B.samples hw 0).2)
  have hd := (G.window hi).toSolid
  obtain ⟨r,hr⟩ := G.padded hi
  apply hr.unique hd (B.unit hu) (B.unit hw) hx
  apply B.split.lift_max hd (B.direction hw) hy hx.1
  rw [← he]
  exact B.split.section_max hd (B.direction hu) hx _ hy.1

end Band

namespace Split

theorem measurable_slope (C : Split X k m) : Measurable C.slope :=
  (show Continuous (fun u : X => ⟪u,C.e⟫) by fun_prop).measurable.inv.smul C.B.proj.continuous_of_finiteDimensional.measurable

end Split

namespace Band
variable (B : Band G)

def label (u : B.M) := B.split.slope u

theorem embedding : MeasurableEmbedding B.label := by
  have : StandardBorelSpace B.M := B.measurable.standardBorel
  exact (B.split.measurable_slope.comp measurable_subtype_coe).measurableEmbedding
    (fun u v he => Subtype.ext (B.injective u.property v.property he))

theorem label_set : MeasurableSet (B.split.slope '' B.M) :=
  B.measurable.image_of_measurable_injOn B.split.measurable_slope B.injective

end Band

end Coordinate

end Sections
end Paper
end
