module

public import Paper.NullJacobian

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

namespace Change
open scoped NNReal
variable {f : X → X} {A : X → X →L[ℝ] X} {S V : Set X}

/-! ## The area formula when uniqueness holds almost everywhere in the target -/

theorem almost_area (μ : Measure X) [μ.IsAddHaarMeasure]
    (hs : MeasurableSet S) (hc : ContinuousOn f S)
    (hd : ∀ᵐ x ∂μ, x ∈ S → HasFDerivAt f (A x) x)
    (hn : ∀ N ⊆ S, μ N = 0 → μ (f '' N) = 0)
    (hr : ∀ y, ∃ x ∈ S, f x = y)
    (hi : ∀ᵐ y ∂μ, ∀ x ∈ S, ∀ z ∈ S, f x = y → f z = y → x = z)
    (g : X → ℝ≥0∞) :
    (∫⁻ x in S, ENNReal.ofReal |(A x).det| * g (f x) ∂μ) = ∫⁻ y, g y ∂μ := by
  obtain ⟨N,hN,hNm,hN₀⟩ := exists_measurable_superset_of_null (ae_iff.mp hd)
  obtain ⟨M,hM,hMm,hM₀⟩ := exists_measurable_superset_of_null (ae_iff.mp hi)
  let G := S \ N
  let B := G ∩ f ⁻¹' M
  let E := G ∩ f ⁻¹' Mᶜ
  have he : MeasurableSet E := measurable_preimage_on (hs.diff hNm) (hc.mono sdiff_subset) hMm.compl
  have hd' (x) (hx : x ∈ G) : HasFDerivAt f (A x) x :=
    (not_not.mp (mt (@hN x) hx.2)) hx.1
  have he' : InjOn f E := by
    intro x hx z hz hxz
    exact (not_not.mp (mt (@hM (f x)) hx.2)) _ hx.1.1 _ hz.1.1 rfl hxz.symm
  have hnull := hn (S ∩ N) inter_subset_left (measure_mono_null inter_subset_right hN₀)
  have hf : ∀ᵐ y ∂μ, y ∈ f '' E := by
    filter_upwards [(ae_iff (μ:=μ) (p:=fun y => y ∉ M)).mpr (by simpa using hM₀),
      (ae_iff (μ:=μ) (p:=fun y => y ∉ f '' (S ∩ N))).mpr (by simpa only [not_not,ofPred_mem_eq] using hnull)] with y hy h
    obtain ⟨x,hx,rfl⟩ := hr y
    exact ⟨x,⟨⟨hx,fun hz => h ⟨x,⟨hx,hz⟩,rfl⟩⟩,hy⟩,rfl⟩
  have hb : μ {x ∈ B | (A x).det ≠ 0} = 0 := regular_null μ (fun x hx => hd' x hx.1)
    (measure_mono_null (by rintro _ ⟨x,hx,rfl⟩;exact hx.2) hM₀)
  conv_rhs => rw [← Measure.restrict_eq_self_of_ae_mem hf,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul μ he
      (f':=A) (fun x hx => (hd' x hx.1).hasFDerivWithinAt) he' g]
  rw [← lintegral_indicator hs,← lintegral_indicator he]
  apply lintegral_congr_ae
  filter_upwards [(ae_iff (μ:=μ) (p:=fun x => x ∉ N)).mpr (by simpa using hN₀),
    (ae_iff (μ:=μ) (p:=fun x => x ∉ {x ∈ B | (A x).det ≠ 0})).mpr (by simpa using hb)] with x h₁ h₂
  by_cases hx : x ∈ E
  · rw [indicator_of_mem hx,indicator_of_mem hx.1.1]
  rw [indicator_of_notMem hx]
  by_cases hx' : x ∈ S
  · have hG : x ∈ G := ⟨hx',h₁⟩
    have heq : (A x).det = 0 := by
      by_contra ht
      exact h₂ ⟨⟨hG,not_not.mp fun h => hx ⟨hG,h⟩⟩,ht⟩
    simp [hx',heq]
  rw [indicator_of_notMem hx']

end Change

end Sections
end Paper
end
