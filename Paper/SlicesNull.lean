module

public import Paper.CommonFaces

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

/-! ## Null sets by varying one parameter

Fubini is applied after translating a single coordinate. The other
coordinates may be held fixed, even when the center of the chosen
coordinate lies outside the allowed set.
-/

theorem slices_null {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    (ν : Measure Y) [ν.IsAddHaarMeasure] {S : Set Y} (hS : MeasurableSet S)
    (T : X →ₗ[ℝ] Y) (h : ∀ y ∈ S, ∀ᵐ x : X, y + T x ∉ S) : ν S = 0 := by
  have hg : ∀ᵐ y ∂ν, ∀ᵐ x : X, y + T x ∉ S := by
    filter_upwards with y
    by_cases hy : ∃ x, y + T x ∈ S
    · obtain ⟨x,hx⟩ := hy
      have hh := (measurePreserving_add_right (volume : Measure X) (-x)).quasiMeasurePreserving.ae
        (h _ hx)
      filter_upwards [hh] with z hz
      have he : y + T x + T (z + -x) = y + T z := by rw [map_add,map_neg];abel
      rwa [he] at hz
    exact Eventually.of_forall (not_exists.mp hy)
  have hm : MeasurableSet {z : Y × X | z.1 + T z.2 ∉ S} :=
    hS.compl.preimage (measurable_fst.add (T.continuous_of_finiteDimensional.measurable.comp measurable_snd))
  obtain ⟨x,hx⟩ := ((Measure.ae_ae_comm (p:=fun y x => y + T x ∉ S) hm).mp hg).exists
  rw [← measure_preimage_add_right ν (T x) S]
  exact measure_eq_zero_iff_ae_notMem.mpr hx

theorem slice_coordinate {n : ℕ} {S : Set (Fin n → X)} (hS : MeasurableSet S)
    (i : Fin n) (h : ∀ z ∈ S, ∀ᵐ x : X, z + Pi.single i x ∉ S) :
    volume S = 0 :=
  slices_null volume hS (LinearMap.single (R:=ℝ) (φ:=fun _ : Fin n => X) i) h

theorem linear_null {S : Set X} (h : volume S = 0) (E : X ≃ₗ[ℝ] X) :
    ∀ᵐ x : X, E x ∉ S := by
  have hh : volume (E ⁻¹' S) = 0 := by
    have he : E ⁻¹' S = E.symm '' S := by
      ext x
      exact ⟨fun hx => ⟨E x,hx,E.symm_apply_apply _⟩,by rintro ⟨y,hy,rfl⟩;simpa⟩
    rw [he]
    change volume (E.symm.toContinuousLinearEquiv '' S) = 0
    rw [Measure.addHaar_image_continuousLinearEquiv,h,mul_zero]
  exact measure_eq_zero_iff_ae_notMem.mp hh

end Paper
end
