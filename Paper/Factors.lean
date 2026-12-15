module

public import Paper.Oblique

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

/-! ## Products in complementary subspaces -/

open Oblique
variable {E F : Submodule ℝ X} {U W : Set X} {b : Bool} {r : ℝ}

def join (hc : IsCompl E F) : (E × F) ≃L[ℝ] X :=
  (E.prodEquivOfIsCompl F hc).toContinuousLinearEquiv

omit [MeasurableSpace X] [BorelSpace X] in
theorem join_image (hc : IsCompl E F) (hU : U ⊆ (E : Set X)) (hW : W ⊆ (F : Set X)) :
    join hc '' ((E.subtype ⁻¹' U) ×ˢ (F.subtype ⁻¹' W)) = U + W := by
  ext x
  constructor
  · rintro ⟨⟨u,w⟩,⟨hu,hw⟩,rfl⟩
    exact add_mem_add (show u.val ∈ U from hu) (show w.val ∈ W from hw)
  · rintro ⟨u,hu,w,hw,rfl⟩
    exact ⟨(⟨u,hU hu⟩,⟨w,hW hw⟩),⟨hu,hw⟩,rfl⟩

theorem Factor.window (hu : Factor b E U) : Window (E.subtype ⁻¹' U) :=
  basedOfWindow'.window
where
  basedOfWindow' : Based (E.subtype ⁻¹' U) :=
    ⟨(E.isClosedEmbedding_subtype E.closed_of_finiteDimensional).isCompact_preimage hu.1,
      hu.2.1.linear_preimage E.subtype,hu.2.2.2.1⟩

theorem Factor.zero (hu : Factor b E U) : (0:X) ∈ U :=
  show (0:E) ∈ E.subtype ⁻¹' U from interior_subset hu.2.2.2.1

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem scaled_in (hU : U ⊆ (E : Set X)) (r : ℝ) : r • U ⊆ (E : Set X) := by
  rintro _ ⟨u,hu,rfl⟩
  exact E.smul_mem r (hU hu)

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem scaled_preimage (E : Submodule ℝ X) (U : Set X) (hr : 0 < r) :
    E.subtype ⁻¹' (r • U) = r • (E.subtype ⁻¹' U) := by
  ext x
  rw [mem_preimage,mem_smul_set_iff_inv_smul_mem₀ hr.ne',mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  rfl

theorem Factor.scale (hu : Factor b E U) (hr : 0 < r) : Factor b E (r • U) := by
  refine ⟨hu.1.smul r,hu.2.1.smul r,scaled_in hu.2.2.1 r,?_,?_⟩
  · rw [scaled_preimage _ _ hr]
    exact (hu.window.smul hr).zero
  intro h
  rw [scaled_preimage _ _ hr,← psi_eq_volume_iff volume (hu.window.smul hr),Tilt.scale volume _ hr,
    scaled_volume volume _ hr.le,
    (psi_eq_volume_iff volume hu.window).mpr (hu.2.2.2.2 h)]

theorem psi_join (μ : Measure X) [μ.IsAddHaarMeasure] (hc : IsCompl E F)
    (hu : Factor b E U) (hw : Factor b F W) :
    psi μ (U+W) = jacobian μ volume volume (join hc) *
      (psi volume (E.subtype ⁻¹' U) * psi volume (F.subtype ⁻¹' W)) := by
  have h := psi_product μ volume volume (join hc) hu.window hw.window
  rwa [join_image hc hu.2.2.1 hw.2.2.1] at h

theorem psi_scaled_join (μ : Measure X) [μ.IsAddHaarMeasure] (hc : IsCompl E F)
    (hu : Factor b E U) (hw : Factor b F W) (hr : 0 < r) :
    psi μ (U+r • W) = r^(Module.finrank ℝ F) * psi μ (U+W) := by
  rw [psi_join μ hc hu (hw.scale hr),psi_join μ hc hu hw,scaled_preimage _ _ hr,
    Tilt.scale volume _ hr]
  ring

theorem volume_join (μ : Measure X) [μ.IsAddHaarMeasure] (hc : IsCompl E F)
    (hu : Factor b E U) (hw : Factor b F W) :
    μ.real (U+W) = jacobian μ volume volume (join hc) *
      (volume.real (E.subtype ⁻¹' U) * volume.real (F.subtype ⁻¹' W)) := by
  have h := volume_product μ volume volume (join hc) (E.subtype ⁻¹' U) (F.subtype ⁻¹' W)
  rwa [join_image hc hu.2.2.1 hw.2.2.1] at h

theorem volume_scaled_join (μ : Measure X) [μ.IsAddHaarMeasure] (hc : IsCompl E F)
    (hu : Factor b E U) (hw : Factor b F W) (hr : 0 < r) :
    μ.real (U+r • W) = r^(Module.finrank ℝ F) * μ.real (U+W) := by
  rw [volume_join μ hc hu (hw.scale hr),volume_join μ hc hu hw,scaled_preimage _ _ hr,
    scaled_volume volume _ hr.le]
  ring

end Paper
end
