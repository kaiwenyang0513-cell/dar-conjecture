module

public import Paper.ZerothField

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

open Matrix Compound
open scoped MatrixOrder
variable {I : Type*} [LinearOrder I] [Fintype I] {p m : ℕ}
    {O : Set Y}

namespace Upper
variable (H : Upper X Y) (b : OrthonormalBasis I ℝ Y)
omit [MeasurableSpace X] [BorelSpace X]

/-! ## Identification of a matrix density on singleton slope fibers -/

variable {ν : Measure Y} {ρ : Y → ℝ} {f : Y → Y}

theorem on_support (hd : Rounded D) (ho : MeasurableSet O) (hf : Measurable f)
    (he : ∀ w ∈ O, H.F.proj '' face D (H.direction w) = {f w})
    (hr : Measurable ρ) (hw : (H.measure D).restrict O =
      (ν.restrict O).withDensity (fun z => ENNReal.ofReal (ρ z)))
    (hp : ∀ᵐ z ∂ν.restrict O, 0 < ρ z) :
    ∀ᵐ z ∂ν.restrict O, DifferentiableAt ℝ (H.grad D) (f z) := by
  have ht : ∀ᵐ x ∂volume.restrict (H.pull D O), DifferentiableAt ℝ (H.grad D) x := by
    filter_upwards [ae_restrict_mem (H.pull_measurable hd ho),ae_restrict_of_ae (H.ae_twice hd)]
      with x hx hx' using hx' hx.1
  rw [← H.inverse_map hd ho hf he] at ht
  have hm := ae_of_ae_map hf.aemeasurable ht
  rw [hw,ae_withDensity_iff hr.ennreal_ofReal] at hm
  filter_upwards [hm,hp] with z hz hz' using hz (ENNReal.ofReal_pos.mpr hz').ne'

theorem identify_entry (hd : Rounded D) (ho : MeasurableSet O) (hO : Bornology.IsBounded O)
    (hf : Measurable f) (he : ∀ w ∈ O, H.F.proj '' face D (H.direction w) = {f w})
    (hr : Measurable ρ) (hw : (H.measure D).restrict O =
      (ν.restrict O).withDensity (fun z => ENNReal.ofReal (ρ z)))
    (hp : ∀ᵐ z ∂ν.restrict O, 0 < ρ z)
    {A : Y → Matrix (Idx I p) (Idx I p) ℝ}
    (ha : Field ν O (H.sectionMatrix b D p) A) (i j : Idx I p) :
    ∀ᵐ z ∂ν.restrict O, A z i j = ρ z * H.density b D p (f z) i j := by
  let g := fun x => H.density b D p x i j
  let r := fun z => ENNReal.ofReal (ρ z)
  have hg : Measurable g := H.density_measurable b D i j
  have hm : Measurable r := hr.ennreal_ofReal
  have hi : Integrable g (volume.restrict (H.pull D O)) := H.entries b hd ho hO p i j
  rw [← H.inverse_map hd ho hf he,integrable_map_measure hg.aestronglyMeasurable hf.aemeasurable,hw,
    integrable_withDensity_iff_integrable_smul' hm (Eventually.of_forall fun _ =>
      ENNReal.ofReal_lt_top)] at hi
  have h : (fun z => A z i j) =ᵐ[ν.restrict O] (fun z => (r z).toReal • g (f z)) := by
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (ha.entries i j).integrableOn hi
    intro T ht _
    have hs := ht.inter ho
    rw [Measure.restrict_restrict ht,← ha.eq _ inter_subset_right hs,
      sectionMatrix,Matrix.of_apply,← H.inverse_map hd hs hf (fun w hw => he w hw.2),
      integral_map hf.aemeasurable hg.aestronglyMeasurable,
      ← Measure.restrict_restrict ht,hw,restrict_withDensity ht,
      integral_withDensity_eq_integral_toReal_smul hm
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),Measure.restrict_restrict ht]
    rfl
  filter_upwards [h,hp] with z hz hz'
  rw [hz]
  simp only [r,ENNReal.toReal_ofReal hz'.le,smul_eq_mul,g]

end Upper

end Sections
end Paper
end
