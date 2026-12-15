module

public import Paper.TaylorCells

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

/-! ## A winning tangent has nearly the right slope -/

theorem slope_bound {b : ℝ} {A : E →L[ℝ] ℝ}
    (hM : 0 ≤ M) (hΔ : 0 < Δ)
    (h₁ : f x ≤ A x + b + M*Δ^2/2)
    (h₂ : ∀ y ∈ closedBall x Δ, A y+b ≤ f y)
    (h₃ : ∀ y ∈ closedBall x Δ, f y ≤ fderiv ℝ f x y + intercept f x + M*Δ^2/2) :
    ‖A - fderiv ℝ f x‖ ≤ M*Δ := by
  have aux (e : E) (he : ‖e‖ = 1) : (A - fderiv ℝ f x) e ≤ M*Δ := by
    have hy : x + Δ • e ∈ closedBall x Δ := by
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,he,
        Real.norm_eq_abs,abs_of_pos hΔ,mul_one]
    have h := (h₂ _ hy).trans (h₃ _ hy)
    rw [map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,intercept] at h
    rw [_root_.sub_apply]
    apply le_of_mul_le_mul_left _ hΔ
    linarith only [h₁,h]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (mul_nonneg hM hΔ.le)
  intro e he
  have hn := aux (-e) (by rw [norm_neg,he])
  rw [map_neg,neg_le] at hn
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨hn,aux e he⟩

theorem close_tangent (hc : ConvexOn ℝ S f) (hs : K ⊆ S) (hd : ∀ u ∈ S, DifferentiableAt ℝ f u)
    (hM : 0 ≤ M) (hΔ : 0 < Δ) (hh : cthickening Δ K ⊆ S)
    (ht : ∀ x ∈ K, ∀ z ∈ closedBall x Δ, f z ≤ fderiv ℝ f x z + intercept f x + M*Δ^2/2)
    (hx : x ∈ K) (hy : y ∈ K) (hw : ∃ z ∈ K, dist x z < Δ ∧
      fderiv ℝ f z x + intercept f z ≤ fderiv ℝ f y x + intercept f y) :
    ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ M*Δ := by
  obtain ⟨z,hz,hdz,hz'⟩ := hw
  exact slope_bound (b:=intercept f y) hM hΔ
    ((ht z hz x (mem_closedBall.mpr hdz.le)).trans (add_le_add hz' le_rfl))
    (fun v hv => tangent_support hc (hs hy) (hh (closedBall_subset_cthickening hx _ hv))
      (hd _ (hs hy))) (ht x hx)

/-- Take a net, and index the tangents by the finite set of slopes
to merge duplicates without changing the maximum. -/
theorem tangent_net [FiniteDimensional ℝ E] (hc : ConvexOn ℝ S f)
    (hk : IsCompact K) (ho : IsOpen S) (hs : K ⊆ S) (hf : ∀ x ∈ S, ContDiffAt ℝ 2 f x)
    (hη : 0 < η) :
    ∃ T : Set (E →L[ℝ] ℝ), T.Finite ∧ (K.Nonempty → T.Nonempty) ∧
      ∃ a : T → ℝ, ∀ i : T, ∀ x ∈ K ∩ cell (fun i : T => i.val) a i,
        ‖i.val - fderiv ℝ f x‖ ≤ η := by
  obtain ⟨R,M,hR,hM,hth,ht⟩ := uniform_remainder hk ho hs hf
  let Δ := min R (η/M)
  have hΔ : 0 < Δ := lt_min hR (div_pos hη hM)
  have h₁ : Δ ≤ R := min_le_left _ _
  have h₂ : M*Δ ≤ η := (le_div_iff₀' hM).mp (min_le_right _ _)
  have hd : ∀ x ∈ S, DifferentiableAt ℝ f x :=
    fun x hx => (hf x hx).differentiableAt (by norm_num)
  obtain ⟨U,hU,hfin,hcover⟩ := hk.finite_cover_balls hΔ
  let T := (fderiv ℝ f) '' U
  have hne (hn : K.Nonempty) : T.Nonempty := by
    obtain ⟨x,hx⟩ := hn
    obtain ⟨z,hz,_⟩ := mem_iUnion₂.mp (hcover hx)
    exact ⟨_,mem_image_of_mem _ hz⟩
  choose Y hy hY using fun i : T => (show ∃ z ∈ U, fderiv ℝ f z = i.val from i.property)
  let a := fun i => intercept f (Y i)
  refine ⟨T,hfin.image _,hne,a,fun i x hx => ?_⟩
  rw [← hY i]
  apply le_trans _ h₂
  refine close_tangent hc hs hd hM.le hΔ ((cthickening_mono h₁ _).trans hth)
    (ht Δ hΔ h₁) hx.1 (hU (hy i)) ?_
  obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp (hcover hx.1)
  let j : T := ⟨fderiv ℝ f z,mem_image_of_mem _ hz⟩
  have he : intercept f z = a j :=
    equal_intercept hc (hs (hU hz)) (hs (hU (hy j))) hd (hY j).symm
  refine ⟨z,hU hz,hxz,?_⟩
  rw [hY i,he]
  change j.val x + a j ≤ i.val x + a i
  rcases eq_or_ne j i with rfl|hn
  · exact le_rfl
  · exact (hx.2 _ hn).le

end Cells
end Paper
end
