module

public import Paper.SweepJacobian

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

open WithLp
variable {R : NormalChart X Y I} {a b c : ℝ} {p : ℕ} {A U : Set X} {y : Y}

variable (R : NormalChart X Y I)

variable [Nontrivial Y]

open Equality Compound Sweep
variable {T M : ℝ}

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {f : Y → ℝ≥0∞}

/-! ## Slicing the volume integral over the swept region -/

omit [Nontrivial Y] in
theorem slab_integral {V : ℝ × X → Y} {S : Set (ℝ × X)} {D₀ : ℝ → Set X}
    (hs : MeasurableSet S) (he : ∀ s x, (s,x) ∈ S ↔ s ∈ Ioo (0:ℝ) T ∧ x ∈ D₀ s)
    (hi : InjOn V S) (hd : ∀ z ∈ S, DifferentiableAt ℝ V z) (hf : Measurable f) :
    (∫⁻ y in V '' S, f y) =
      ∫⁻ s in Ioo (0:ℝ) T, ∫⁻ x in D₀ s, ENNReal.ofReal (R.jac (fderiv ℝ V (s,x))) *
        f (V (s,x)) := by
  have hc : ContinuousOn V S := fun z hz => (hd z hz).continuousAt.continuousWithinAt
  have hj := (R.jac_continuous.measurable.comp (measurable_fderiv ℝ V)).ennreal_ofReal
  have hh : AEMeasurable (fun z => ENNReal.ofReal (R.jac (fderiv ℝ V z)) *
      f (V z)) ((volume.prod volume).restrict S) := hj.aemeasurable.mul (hf.comp_aemeasurable
    (hc.aemeasurable (μ:=volume.prod volume) hs))
  rw [R.substitute hs hi (fun z hz => (hd z hz).hasFDerivAt),← lintegral_indicator hs]
  change (∫⁻ z, _ ∂volume.prod volume) = _
  rw [lintegral_prod _ ((aemeasurable_indicator_iff hs).mpr hh),
    ← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro s
  by_cases ht : s ∈ Ioo (0:ℝ) T
  · have hm : MeasurableSet (D₀ s) := by
      rw [show D₀ s = (fun x => (s,x)) ⁻¹' S by ext x; simp [he,ht]]
      exact hs.preimage (measurable_const.prodMk measurable_id)
    rw [indicator_of_mem ht,← lintegral_indicator hm]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ D₀ s
    · rw [indicator_of_mem ((he s x).mpr ⟨ht,hx⟩),indicator_of_mem hx]
    rw [indicator_of_notMem (show (s,x) ∉ S from fun h => hx ((he s x).mp h).2),
      indicator_of_notMem hx]
  rw [indicator_of_notMem ht]
  have hn (x : X) : (s,x) ∉ S := fun h => ht ((he s x).mp h).1
  simp only [indicator_of_notMem (hn _),lintegral_zero]

variable {R}

theorem Track.integrate (h : R.Track K L T) (hf : Measurable f) :
    (∫⁻ y in Sweep.region K L T, f y) =
      ∫⁻ s in Ioo (0:ℝ) T, ∫⁻ x in R.contactDomain (blend K L s) L,
        ENNReal.ofReal (gap K L (R.normal (blend K L s) x) * R.area (blend K L s) x) *
          f (R.ray (blend K L s) x) := by
  rw [← h.onto,R.slab_integral (T:=T) (D₀:=fun s => R.contactDomain (blend K L s) L)
    h.opened.measurableSet (fun _ _ => Iff.rfl) h.injective
    (fun _ hz => (h.path_deriv hz).differentiableAt) hf]
  refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  refine setLIntegral_congr_fun (R.contact_open (h.toTube.window
    (h.toTube.in_bounds (Ioo_subset_Icc_self hs))) L).measurableSet fun x hx => ?_
  rw [h.flux (z:=(s,x)) ⟨hs,hx⟩]
  rfl

end NormalChart
end Paper
end
