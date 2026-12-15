module

public import Paper.ExhaustCells

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Cells
open Real Scalar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} {L : ι → E →L[ℝ] ℝ} {a b : ι → ℝ} {i j : ι} {x y : E}
    {r s : ℝ} {S : Set E}

variable {f g : E → ℝ} {J F G : Set E} {η : ℝ} {m k : ℕ}

open Triangle Growth
variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {φ u v w : E → ℝ}
    {δ ε α β : ℝ} {n l p : ℕ} {D : E → E → ℝ}

/-! ## Growth on the whole open mark -/

namespace Estimates

variable (h : Estimates μ J F G f g v u w φ D s δ α β n l p)
include h

theorem smaller_margin (hs : S ⊆ J) (hn : S.Nonempty) (ho : IsOpen S) (hc : Convex ℝ S) :
    Margin μ S F G f g v s δ n := by
  intro m L a b
  have h₀ := h.margin m L a b
  have h₁ := h.left.tilt 1 L a
  have h₂ := h.right.tilt (s-1) L b
  have h₃ := h.total.tilt ((s-1)/s) L (a+b)
  have hJ := h₁.cut h.source.open_set h.source.convex h.source.nonempty h.sub
  have hS := hJ.cut ho hc hn hs
  have hle := setIntegral_mono_set (hJ.integrable μ)
    ((ae_restrict_mem h.source.open_set.measurableSet).mono fun _ hx => (hJ.pos _ hx).le)
    (Eventually.of_forall fun _ hx => hs hx)
  have hp := hS.total_pos μ
  have ht := h₃.total_pos μ
  exact h₀.trans (div_le_div_of_nonneg_left
    (mul_nonneg (mul_nonneg (pow_pos (coeff_pos h.exponent.1) _).le (h₁.total_pos μ).le)
      (h₂.total_pos μ).le)
    (mul_pos (rpow_pos_of_pos ht _) (rpow_pos_of_pos hp _))
    (mul_le_mul_of_nonneg_left (rpow_le_rpow hp.le hle (sub_nonneg.mpr h.exponent.2.le))
      (rpow_pos_of_pos ht _).le))

theorem restrict (hs : S ⊆ J) (hn : S.Nonempty) (ho : IsOpen S) (hc : Convex ℝ S) :
    Estimates μ S F G f g v u w φ D s δ α β n l p := by
  have ht := h.target.cut ((ho.smul₀ h.alpha.ne').add_right)
    ((hc.smul α).add (h.right.convex.smul β))
    (hn.smul_set.add h.right.nonempty.smul_set)
    (Set.add_subset_add_right (smul_set_mono hs))
  exact ⟨h.exponent,h.left,h.right,h.total,h.source.cut ho hc hn hs,ht,
    hs.trans h.sub,h.dimension,h.derivative.mono (Set.prod_mono_left hs),
    h.alpha,h.beta,h.smaller_margin hs hn ho hc,fun x hx => h.matrix x (hs hx),
    fun x hx => h.polynomial x (hs hx)⟩

theorem whole (hc : ConvexOn ℝ F φ) (hd : ∀ x ∈ F, ContDiffAt ℝ 2 φ x) :
    (∫ z in J, u z ∂μ) * (α^l + β*α^(l-1)*((l:ℝ)+δ)) ≤
      ∫ z in α • J+β • G, w z ∂μ := by
  obtain ⟨x,hx⟩ := h.source.nonempty
  apply le_of_tendsto ((exhaust h.source hx μ).mul_const _)
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ)<1)] with r hr
  let B := AffineMap.homothety x r '' J
  have hs : closure B ⊆ J := inner_copy h.source hx hr
  have ht := h.restrict (subset_closure.trans hs) (h.source.nonempty.image _)
    (AffineMap.homothety_isOpenMap x r hr.1.ne' _ h.source.open_set)
    (h.source.convex.affine_image _)
  have hl : α • B + β • G ⊆ α • J + β • G :=
    Set.add_subset_add_right (smul_set_mono (subset_closure.trans hs))
  exact (ht.projected hc hd (hs.trans h.sub)).trans
    (setIntegral_mono_set (h.target.integrable μ)
      ((ae_restrict_mem h.target.open_set.measurableSet).mono fun _ hq => (h.target.pos _ hq).le)
      (Eventually.of_forall fun _ hz => hl hz))

end Estimates

end Cells
end Paper
end
