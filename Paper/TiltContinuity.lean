module

public import Paper.TiltHeight
public import Paper.UniformGradients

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
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Z] [BorelSpace Z]

/-! ## Variation of the projected slope as the tilt changes -/

open TopologicalSpace

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ V] in
theorem joint_proj :
    Continuous (Function.uncurry fun t : V => ⇑(C.proj H t)) := by
  change Continuous fun p : V × X => toLp 2 (C.out H p.2,C.score H p.1 p.2)
  exact (WithLp.homeomorphProd 2 Z ℝ).symm.continuous.comp
    ((C.out H).continuous_of_finiteDimensional.comp continuous_snd |>.prodMk
      ((continuous_const.inner continuous_snd).add (continuous_fst.inner
        (C.A.proj.continuous_of_finiteDimensional.comp
          (H.F.proj.continuous_of_finiteDimensional.comp continuous_snd)))))

def projected (hd : Rounded D) (t : V) : NonemptyCompacts (Vertical Z) :=
  (⟨⟨D,hd.compact⟩,hd.ne⟩ : NonemptyCompacts X).map (C.proj H t) (C.proj H t).continuous

omit [FiniteDimensional ℝ V] in
theorem tilt_cont (hd : Rounded D) (hq : q ∈ C.room H D) :
    Continuous (fun t => C.remaining H D t q) := by
  have hh : Continuous (C.projected H hd) :=
    (continuous_const (y:=(⟨⟨D,hd.compact⟩,hd.ne⟩ : NonemptyCompacts X))).nonemptyCompacts_map'
      (C.joint_proj H)
  apply continuous_iff_seqContinuous.mpr
  intro u t hu
  have hg := (down Z).grad_limit ((hh.tendsto t).comp hu) (C.rounded H hd t)
    (fun n => C.rounded H hd (u n)) (isCompact_singleton (x:=q))
    (singleton_subset_iff.mpr (show q ∈ (down Z).base (C.body H D t) by rwa [C.base H]))
  exact hg.tendsto_at (mem_singleton q)

end Planes

end Tilted

end Sections
end Paper
end
