module

public import Paper.CellCover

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

open Metric SectionData
variable {f : E → ℝ} {K J : Set E} {M R Δ η : ℝ}

/-! ## A uniform quadratic remainder on a compact set -/

def intercept (f : E → ℝ) (x : E) := f x - fderiv ℝ f x x

theorem tangent_support (hc : ConvexOn ℝ S f) (hx : x ∈ S) (hy : y ∈ S)
    (hd : DifferentiableAt ℝ f x) :
    fderiv ℝ f x y + intercept f x ≤ f y := by
  have h := tangent hc.neg hd.neg hx hy
  rw [hd.hasFDerivAt.neg.fderiv,_root_.neg_apply,map_sub,Pi.neg_apply,Pi.neg_apply] at h
  unfold intercept
  linarith

theorem equal_intercept (hc : ConvexOn ℝ S f) (hx : x ∈ S) (hy : y ∈ S)
    (hd : ∀ z ∈ S, DifferentiableAt ℝ f z)
    (he : fderiv ℝ f x = fderiv ℝ f y) : intercept f x = intercept f y := by
  have h₁ := tangent_support hc hx hy (hd x hx)
  have h₂ := tangent_support hc hy hx (hd y hy)
  unfold intercept at h₁ h₂ ⊢
  rw [he] at h₁ ⊢
  linarith

theorem taylor_bound (hd : ∀ u ∈ closedBall x Δ, DifferentiableAt ℝ f u)
    (hd' : ∀ u ∈ closedBall x Δ, DifferentiableAt ℝ (fderiv ℝ f) u)
    (hM : 0 ≤ M) (hb : ∀ u ∈ closedBall x Δ, ‖fderiv ℝ (fderiv ℝ f) u‖ ≤ M/2)
    (hΔ : 0 < Δ) (hy : y ∈ closedBall x Δ) :
    f y ≤ fderiv ℝ f x y + intercept f x + M * Δ^2/2 := by
  have hc := convex_closedBall x Δ
  have hx := mem_closedBall_self (x:=x) hΔ.le
  have hz (z : E) (hz : z ∈ closedBall x Δ) : ‖z-x‖ ≤ Δ :=
    (dist_eq_norm z x) ▸ (mem_closedBall.mp hz)
  have h₁ (z : E) (h : z ∈ closedBall x Δ) :
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ M/2*Δ :=
    (hc.norm_image_sub_le_of_norm_fderiv_le hd' hb hx h).trans
      (mul_le_mul_of_nonneg_left (hz _ h) (by positivity))
  have h₂ := (hc.norm_image_sub_le_of_norm_fderiv_le' hd h₁ hx hy).trans
    (mul_le_mul_of_nonneg_left (hz _ hy) (by positivity))
  rw [Real.norm_eq_abs,map_sub] at h₂
  unfold intercept
  linarith only [(le_abs_self _).trans h₂]

theorem uniform_remainder [FiniteDimensional ℝ E] (hk : IsCompact K)
    (ho : IsOpen S) (hs : K ⊆ S) (hf : ∀ x ∈ S, ContDiffAt ℝ 2 f x) :
    ∃ R M : ℝ, 0 < R ∧ 0 < M ∧ cthickening R K ⊆ S ∧
      ∀ Δ : ℝ, 0 < Δ → Δ ≤ R → ∀ x ∈ K, ∀ y ∈ closedBall x Δ,
        f y ≤ fderiv ℝ f x y + intercept f x + M * Δ^2/2 := by
  obtain ⟨R,hR,h₁⟩ := hk.exists_cthickening_subset_open ho hs
  have hd (x : E) (hx : x ∈ S) : ContDiffAt ℝ 1 (fderiv ℝ f) x :=
    (hf _ hx).fderiv_right (by norm_num)
  have h₂ : ContinuousOn (fderiv ℝ (fderiv ℝ f)) (cthickening R K) :=
    fun x hx => ((hd _ (h₁ hx)).continuousAt_fderiv one_ne_zero).continuousWithinAt
  obtain ⟨B,hB⟩ := (hk.cthickening (r:=R)).exists_bound_of_continuousOn
    (f:=fderiv ℝ (fderiv ℝ f)) h₂
  let M := 2*(|B|+1)
  have hM : 0 < M := by unfold M; positivity
  refine ⟨R,M,hR,hM,h₁,fun Δ hΔ hR' x hx y hy => ?_⟩
  have hb : closedBall x Δ ⊆ cthickening R K :=
    (closedBall_subset_cthickening hx _).trans (cthickening_mono hR' _)
  exact taylor_bound
    (fun z hz => (hf z (h₁ (hb hz))).differentiableAt (by norm_num))
    (fun z hz => (hd z (h₁ (hb hz))).differentiableAt one_ne_zero)
    hM.le (fun z hz => (hB z (hb hz)).trans (by unfold M; linarith [le_abs_self B])) hΔ hy

end Cells
end Paper
end
