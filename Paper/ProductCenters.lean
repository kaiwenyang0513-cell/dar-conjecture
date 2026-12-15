module

public import Paper.Factors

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

open Oblique
variable {E F : Submodule ℝ X} {U W : Set X} {b : Bool} {r : ℝ}

/-! ## Projecting the centered uniform product measure onto a factor -/

theorem window_join (hc : IsCompl E F) (hu : Factor b E U) (hw : Factor b F W) :
    Window (U+W) := by
  rw [← join_image hc hu.2.2.1 hw.2.2.1]
  refine image_window (join hc) (hu.window.compact.prod hw.window.compact)
    (hu.window.convex.prod hw.window.convex) ?_
  rw [interior_prod_eq]
  exact ⟨hu.window.zero,hw.window.zero⟩

theorem projected_center (hc : IsCompl E F) (hu : Factor false E U) (hw : Factor false F W)
    (he : Paper.center μ (U+W) = 0) : Factor true E U := by
  have hd := window_join hc hu hw
  have hz := (zero_center_iff μ hd.toSolid).mp he
  let e := join hc
  let A := E.subtype ⁻¹' U
  let B := F.subtype ⁻¹' W
  refine ⟨hu.1,hu.2.1,hu.2.2.1,hu.2.2.2.1,fun _ => (zero_center_iff volume hu.window.toSolid).mpr ?_⟩
  apply ext_inner_left ℝ
  intro v
  let g : X →L[ℝ] ℝ := (innerSL ℝ v).comp
    ((ContinuousLinearMap.fst ℝ E F).comp e.symm.toContinuousLinearMap)
  have hi : IntegrableOn (fun x => x) (U+W) μ :=
    continuous_id.continuousOn.integrableOn_compact hd.compact
  have h₀ : (∫ x in U+W, g x ∂μ) = 0 := by
    rw [g.integral_comp_comm hi,hz,map_zero]
  have hg (y : E) (z : F) : g (e (y,z)) = ⟪v,y⟫ * 1 := by
    change ⟪v,(e.symm (e (y,z))).1⟫ = _
    rw [e.symm_apply_apply,mul_one]
  have h := product_integral μ volume volume e A B (fun y => ⟪v,y⟫) (fun _ => 1) g hg
  rw [show e '' (A ×ˢ B) = U+W from join_image hc hu.2.2.1 hw.2.2.1,h₀,
    setIntegral_const,smul_eq_mul,mul_one] at h
  have hi' : IntegrableOn (fun x => x) A volume :=
    continuous_id.continuousOn.integrableOn_compact hu.window.compact
  rw [inner_zero_right,← integral_inner hi']
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left
    (jacobian_pos μ volume volume e).ne')).resolve_right (hw.window.pos volume).ne'

theorem centered_join_volume (μ : Measure X) [μ.IsAddHaarMeasure] (hc : IsCompl E F)
    (hu : Factor true E U) (hw : Factor true F W) : psi μ (U+W) = μ.real (U+W) := by
  rw [psi_join μ hc hu hw,volume_join μ hc hu hw,(psi_eq_volume_iff volume hu.window).mpr
    (hu.2.2.2.2 rfl),(psi_eq_volume_iff volume hw.window).mpr (hw.2.2.2.2 rfl)]

theorem centered_model (h : Model false K L) (he : Paper.center μ K = 0) : Model true K L := by
  rcases h with hd|⟨E,F,U,W,r,hc,hE,hF,hr,hr',hu,hw,hK,hL⟩
  · exact .inl hd
  rw [hK] at he
  have h₁ := projected_center hc hu (hw.scale hr) he
  rw [add_comm] at he
  have h₂ := (projected_center hc.symm (hw.scale hr) hu he).scale (inv_pos.mpr hr)
  rw [inv_smul_smul₀ hr.ne'] at h₂
  exact .inr ⟨E,F,U,W,r,hc,hE,hF,hr,hr',h₁,h₂,hK,hL⟩

end Paper
end
