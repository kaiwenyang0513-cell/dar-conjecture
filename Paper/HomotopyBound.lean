module

public import Paper.FormHomotopy

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace DeRham
open ContinuousAlternatingMap
open scoped ContDiff
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {p k : ℕ} {S U : Set X} {x y z : X}

/-! ## Uniform bounds for a smooth homotopy on a compact set -/

variable [FiniteDimensional ℝ X] {F : X × ℝ → Y}

theorem transit_bound (hf : ContDiff ℝ ∞ F) (hs : IsCompact S) (p : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a : Smooth Y (p+1), ∀ c : ℝ, 0 ≤ c →
      (∀ x ∈ S, ∀ t ∈ Icc (0:ℝ) 1, ‖a.val (F (x,t))‖ ≤ c) →
      ∀ x ∈ S, ‖(transit F hf a).val x‖ ≤ M * c := by
  obtain ⟨R,hR⟩ := (hs.prod (isCompact_Icc (a:=(0:ℝ)) (b:=1))).exists_bound_of_continuousOn
    (hf.continuous_fderiv (by simp)).continuousOn
  refine ⟨‖time X p‖ * |R|^(p+1),by positivity,?_⟩
  intro a c hc ha x hx
  change ‖∫ t in Icc (0:ℝ) 1, time X p ((a.val (F (x,t))).compContinuousLinearMap
    (fderiv ℝ F (x,t)))‖ ≤ _
  have hh : volume.real (Icc (0:ℝ) 1) = 1 := by simp [measureReal_def,Real.volume_Icc]
  refine (norm_setIntegral_le_of_norm_le_const (C:=‖time X p‖ * |R|^(p+1)*c)
    isCompact_Icc.measure_lt_top ?_).trans_eq (by rw [hh,mul_one])
  intro t ht
  refine ((time X p).le_opNorm _).trans ?_
  rw [mul_assoc _ _ c,mul_comm (|R|^(p+1))]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_compContinuousLinearMap_le _ _).trans
  rw [Fintype.card_fin]
  exact mul_le_mul (ha x hx t ht)
    (pow_le_pow_left₀ (norm_nonneg _) ((hR (x,t) ⟨hx,ht⟩).trans (le_abs_self _)) _)
    (by positivity) hc

theorem transit_zero (hf : ContDiff ℝ ∞ F) {a : Smooth Y (p+1)}
    (ha : ∀ t ∈ Icc (0:ℝ) 1, a.val (F (x,t)) = 0) : (transit F hf a).val x = 0 := by
  obtain ⟨M,_,h⟩ := transit_bound hf (isCompact_singleton (x:=x)) p
  have hh := h a 0 le_rfl (by
    rintro _ rfl t ht
    rw [ha t ht,norm_zero]) x (mem_singleton x)
  rwa [mul_zero,norm_le_zero_iff] at hh

end DeRham
end Paper
end
