module

public import Paper.SweepControl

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

open Equality Sections.Windows
namespace Sweep
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {K L D : Set Y} {a b c d s t r T M : ℝ} {u v w x y z : Y}
    {P Z : ℕ → Set Y} {q : ℕ → Y} {τ : ℕ → ℝ}

variable [Nontrivial Y]
open scoped NNReal
namespace Control
variable (h : Control K L T a c M)
include h

/-! ## Lipschitz estimates for entry time and the unit normal -/

theorem lower (hy : y ∈ region K L T) : c ≤ gap K L (outward K L y) :=
  h.margin _ (Ioo_subset_Icc_self (h.toTube.occurs hy).1)
    _ (h.toTube.unit hy) _ (interior_subset hy.1.1) (h.toTube.face_at hy)

theorem norm_grad (hy : y ∈ region K L T) : ‖gradient K L y‖ ≤ c⁻¹ := by
  rw [gradient,norm_smul,Real.norm_eq_abs,h.toTube.unit hy,mul_one,
    abs_of_pos (inv_pos.mpr (h.toTube.gap_pos hy))]
  exact inv_anti₀ h.speed_pos (h.lower hy)

theorem time_bound (hx : x ∈ region K L T) (hy : y ∈ region K L T) :
    |time K L x - time K L y| ≤ c⁻¹ * ‖x-y‖ := by
  have aux (x y : Y) (hx : x ∈ region K L T) (hy : y ∈ region K L T) :
      time K L x - time K L y ≤ c⁻¹ * ‖x-y‖ := by
    have he := h.toTube.supports hx hy
    rw [← neg_sub x y,inner_neg_right,neg_le] at he
    rw [neg_sub] at he
    exact he.trans ((real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (h.norm_grad hx) (norm_nonneg _)))
  refine abs_le.mpr ⟨?_,aux _ _ hx hy⟩
  rw [neg_le,neg_sub,norm_sub_rev]
  exact aux _ _ hy hx

theorem time_lip : LipschitzOnWith (Real.toNNReal c⁻¹) (time K L) (region K L T) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.dist_eq,dist_eq_norm,Real.coe_toNNReal _ (inv_nonneg.mpr h.speed_pos.le)]
  exact h.time_bound hx hy

theorem move (hy : y ∈ region K L T) (ht' : t ∈ Ioo (0:ℝ) 1) :
    ∃ z ∈ face (blend K L t) (outward K L y),
      ‖z-y‖ ≤ |t-time K L y| * (M+M) := by
  have he := h.toTube.occurs hy
  obtain ⟨v,hv,w,hw,heq⟩ := h.toTube.translate_face
    ⟨he.1.1,he.2.1.2⟩ (h.toTube.face_at hy)
  refine ⟨_,h.toTube.carry hv hw ht',?_⟩
  rw [show (1-t) • v+t • w-y = (t-time K L y) • (w-v) by
    conv_lhs => rhs; rw [heq]
    module,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (h.outerL w hw.1) (h.outerK v hv.1))) (abs_nonneg _)

theorem normal_bound (hx : x ∈ region K L T) (hy : y ∈ region K L T) :
    ‖outward K L x-outward K L y‖ ≤ ((1+c⁻¹*(M+M))/((1-T)*a))*‖x-y‖ := by
  have he := h.toTube.occurs hx
  obtain ⟨z,hz,hz'⟩ := h.move hy ⟨he.1.1,he.2.1.2⟩
  apply ((NormalChart.blend_ball h.ballPart h.second he.2.1).lipschitz
    (h.toTube.window he.2.1).toSolid (h.toTube.unit hx) (h.toTube.unit hy)
      (h.toTube.face_at hx) hz).trans
  rw [div_mul_eq_mul_div]
  apply div_le_div₀ (by have hp := h.size_pos; have hc := h.speed_pos; positivity) _
    (mul_pos (sub_pos.mpr h.duration.2) h.ballPart.1)
    (mul_le_mul_of_nonneg_right (sub_le_sub_left he.1.2.le 1) h.ballPart.1.le)
  have hb := hz'.trans (mul_le_mul_of_nonneg_right (h.time_bound hx hy)
    (add_nonneg h.size_pos.le h.size_pos.le))
  rw [norm_sub_rev] at hb
  exact (norm_sub_le_norm_sub_add_norm_sub x y z).trans
    ((add_le_add le_rfl hb).trans_eq (by ring))

end Control
end Sweep
end Paper
end
