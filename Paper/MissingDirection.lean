module

public import Paper.StereographicForms
public import Paper.ChartDegree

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

namespace DeRham
open scoped ContDiff
open Submodule
namespace SphereChart
variable {e x : X} {S W : Set X} {p : ℕ}
omit [MeasurableSpace X] [BorelSpace X]

/-! ## Removing the top degree by avoiding a missing radial direction -/

omit [FiniteDimensional ℝ X] in
theorem avoids (he : ‖e‖ = 1) (hx : x ≠ 0) (hn : ‖x‖⁻¹ • x ≠ e) :
    ⟪e,x⟫ < ‖x‖ := by
  have hh : ⟪e,x⟫ ≤ ‖x‖ := (real_inner_le_norm e x).trans_eq (by rw [he,one_mul])
  apply hh.lt_of_ne
  intro hi
  have h₁ : x = ‖x‖ • e := by
    apply sub_eq_zero.mp
    rw [← norm_eq_zero,← sq_eq_zero_iff,norm_sub_sq_real,real_inner_smul_right,
      real_inner_comm e,hi,norm_smul,Real.norm_eq_abs,abs_norm,he]
    ring
  exact hn (by
    conv_lhs => arg 2; rw [h₁]
    rw [inv_smul_smul₀ (norm_ne_zero_iff.mpr hx)])

theorem extend (he : ‖e‖ = 1) (hs : IsCompact S) (h : ∀ x ∈ S, ⟪e,x⟫ < ‖x‖) :
    ∃ f : X → Plane e, ContDiff ℝ ∞ f ∧ ∀ x ∈ S, back e (f x) = ‖x‖⁻¹ • x := by
  obtain ⟨g,hg,hg₀,hg'⟩ := Nerve.Caps.cut hs.isClosed.isOpen_compl
  let b := fun x => ‖x‖^2 + g x
  have hb (x) : ⟪e,x⟫ < √(b x) ∧ 0 < b x := by
    by_cases hx : x ∈ S
    · have hn : g x = 0 := Classical.byContradiction fun hh => (hg' x).mp hh hx
      have hu : x ≠ 0 := by
        intro hh
        have hh' := h x hx
        simp [hh] at hh'
      rw [show b x = ‖x‖^2 by simp [b,hn],Real.sqrt_sq (norm_nonneg _)]
      exact ⟨h x hx,sq_pos_of_pos (norm_pos_iff.mpr hu)⟩
    have hl := (hg₀ x).lt_of_ne ((hg' x).mpr hx).symm
    have hp : ‖x‖^2 < b x := lt_add_of_pos_right _ hl
    exact ⟨(real_inner_le_norm _ _).trans_lt (by rw [he,one_mul];exact Real.lt_sqrt_of_sq_lt hp),
      (sq_nonneg _).trans_lt hp⟩
  have hc : ContDiff ℝ ∞ (fun x => (√(b x) - ⟪e,x⟫)⁻¹) :=
    ((((contDiff_id.norm_sq ℝ).add hg).sqrt (fun x => (hb x).2.ne')).sub
      (contDiff_const.inner ℝ contDiff_id)).inv (fun x => (sub_pos.mpr (hb x).1).ne')
  refine ⟨fun x => (√(b x)-⟪e,x⟫)⁻¹ • (Plane e).orthogonalProjectionOnto x,
    hc.smul (Plane e).orthogonalProjectionOnto.contDiff,?_⟩
  intro x hx
  have hn : g x = 0 := Classical.byContradiction fun hh => (hg' x).mp hh hx
  dsimp only
  rw [show b x = ‖x‖^2 by simp [b,hn],Real.sqrt_sq (norm_nonneg _)]
  exact inverse he (h _ hx)

theorem dimension (hd : 1 < d) (hs : IsCompact S) (he : ‖e‖ = 1)
    (h : ∀ x ∈ S, x ≠ 0 ∧ ‖x‖⁻¹ • x ≠ e)
    (hi : ∀ x ∈ S, ∀ t ∈ Icc (0:ℝ) 1, x + t • (‖x‖⁻¹ • x-x) ∈ W)
    (ha : Detected p S W) : p < d-1 := by
  have hn := norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)
  have hr : Module.finrank ℝ (Plane e) = d-1 := by
    have hh := (ℝ ∙ e).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hn] at hh
    unfold Plane
    omega
  obtain ⟨f,hf,hg⟩ := extend he hs (fun _ hx => avoids he (h _ hx).1 (h _ hx).2)
  rw [← hr]
  exact ha.lt_of_chart (by omega) hf (back_smooth he) (by
    intro x hx
    rw [hg x hx]
    exact hi x hx)

end SphereChart

end DeRham
end Paper
end
