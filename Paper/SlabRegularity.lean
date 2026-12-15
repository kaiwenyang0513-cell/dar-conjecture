module

public import Paper.VolumeLayer
public import Paper.DensityLocality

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
namespace NormalChart
variable {X Y I : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [LinearOrder I] [Fintype I]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] {K L D : Set Y} {i j : I} {x v : X}
    {s t r : ℝ} {z : ℝ × X} {u w : Y}
variable {N : NormalChart X Y I}

variable [Nontrivial Y] {A : Set ℝ} {U T : Set X}

open Equality
variable {a b c d q : ℝ} {F G : Y → ℝ} {y : Y}

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    {f : X → ℝ} {W : Set X}

/-! ## The moving edge has measure zero in the normal chart -/

omit [MeasurableSpace X] [BorelSpace X] [Nontrivial Y] in
theorem Pair.mass_continuous (H : Pair K L) (N : NormalChart X Y I) :
    Continuous (N.mass K L) := by
  rw [show N.mass K L = fun z => |(N.toAmbient.symm.toContinuousLinearMap.comp
    (fderiv ℝ (N.position K L) z)).det| from (funext (N.motion_det K L)).symm]
  exact (ContinuousLinearMap.continuous_det.comp (continuous_const.clm_comp
    ((H.position_smooth N).continuous_fderiv (by simp)))).abs

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [Nontrivial Y] in
theorem Pair.depth_continuous (H : Pair K L) (N : NormalChart X Y I) :
    Continuous (N.chart K L).depth :=
  continuous_const.sub ((rate_continuous H.second).comp (H.position_smooth N).continuous)

omit [FiniteDimensional ℝ X] [Nontrivial Y] in
theorem Pair.slab_measurable (H : Pair K L) (N : NormalChart X Y I) (a b : ℝ) :
    MeasurableSet (N.slab K L a b) :=
  (measurableSet_Ioc.preimage measurable_fst).inter
    (isOpen_lt continuous_const (H.depth_continuous N)).measurableSet

theorem Pair.edge_null (H : Pair K L) (N : NormalChart X Y I) (ht : t ∈ Ico 0 1)
    (μ : Measure X) [μ.IsAddHaarMeasure] :
    ∀ᵐ x ∂μ, (N.chart K L).depth (t,x) ≠ 0 := by
  let h := (N.chart K L).depth
  let E := {x | h (t,x) = 0}
  have hm : MeasurableSet E :=
    (isClosed_eq ((H.depth_continuous N).comp
      (continuous_const.prodMk continuous_id)) continuous_const).measurableSet
  suffices hu : μ E = 0 from measure_eq_zero_iff_ae_notMem.mp hu
  by_contra hn
  have hn' : NeZero (μ.restrict E) := ⟨fun hz => hn (by
    simpa using congrArg (fun ν : Measure X => ν univ) hz)⟩
  obtain ⟨x,hx,hd⟩ := ((ae_restrict_mem (μ:=μ) hm).and (unique_ae μ hm)).exists
  have he : h (t,x) = 0 := hx
  have hv : point K L t (N.u x) ∈ L :=
    (rate_iff H.second).mp (sub_nonneg.mp he.ge)
  have hg := H.speed_positive (N.unit x) ht.2 hv
  have hc : ContDiffAt ℝ ∞ h (t,x) := (H.valid ⟨ht.1,ht.2.le⟩ hg).depth
  have hf := ((hc.differentiableAt (by simp)).hasFDerivAt.comp x
    ((hasFDerivAt_const (F:=ℝ) t x (𝕜:=ℝ)).prodMk (hasFDerivAt_id (𝕜:=ℝ) x))).hasFDerivWithinAt
      (s:=E)
  have hz := (hasFDerivAt_const (F:=ℝ) (0:ℝ) x (𝕜:=ℝ)).hasFDerivWithinAt (s:=E)
  have hh := hd.eq hf (hz.congr (fun _ hy => hy) he)
  obtain ⟨v,hv⟩ := H.transverse N ht he
  apply hv
  exact congrArg (fun M : X →L[ℝ] ℝ => M v) hh

end NormalChart
end Paper
end
