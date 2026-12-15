module

public import Paper.Minimum
public import Paper.Stability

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

/-! ## Section 1. The implication from Theorem B to Theorem A

B is a named premise of this implication. The later reduction to a
symmetric violating pair has no such premise. -/

def Optimized (μ : Measure X) (K L : Set X) : Prop :=
  rhs d (psi μ K) (psi μ L) (psi μ (K ∩ L)) ≤ root d (psi μ (K+L))

theorem optimized_euclidean (b : TheoremB) {n : ℕ} (hn : 0 < n)
    {P Q : Set (Rn n)} (hp : Window P) (hq : Window Q) :
    Optimized volume P Q := by
  unfold Optimized
  rw [finrank_euclideanSpace_fin]
  exact (b n hn P Q (basedOfWindow hp) (basedOfWindow hq)).2

theorem weighted_bm (μ : Measure X) [μ.IsAddHaarMeasure]
    (hk : Window K) (hl : Window L) (hw : Optimized μ K L) :
    root d (psi μ K) + root d (psi μ L) ≤ root d (psi μ (K+L)) := by
  have h := psi_pos μ (hk.inter hl)
  have h₁ := root_mono d h.le (Tilt.mono hk.compact (inter_subset_left (t := L)))
  have h₂ := root_mono d h.le (Tilt.mono hl.compact (inter_subset_right (s := K)))
  unfold Optimized at hw
  have he := rhs_gain d (psi_pos μ hk) (psi_pos μ hl) h
  have hn := div_nonneg (mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)) (root_pos d h).le
  linarith only [he,hn,hw]

theorem chain (μ : Measure X) [μ.IsAddHaarMeasure] (hd : d ≠ 0) (hk : Solid K) (hl : Solid L)
    (hw : Optimized μ (align μ K) (align μ L)) :
    let F := rhs d (μ.real K) (μ.real L)
    let Z₀ := psi μ (align μ K ∩ align μ L)
    let Zs := psi μ (align μ K + align μ L)
    F (overlap μ K L) ≤ F (alignedOverlap μ K L) ∧
    F (alignedOverlap μ K L) ≤ F Z₀ ∧ F Z₀ ≤ root d Zs ∧
    root d Zs ≤ root d (μ.real (K+L)) := by
  have hK := alignment μ hk
  have hL := alignment μ hl
  obtain ⟨hx,hxy,_⟩ := aligned_max μ hk hl
  obtain ⟨_,ha,hb⟩ := overlap_limits μ hk.compact hl.compact hk.full hl.full
  refine ⟨rhs_anti hd hx hxy ha hb,
    rhs_anti hd (psi_pos μ (hK.toWindow.inter hL.toWindow)) (le_volume μ _)
      (hxy.trans ha) (hxy.trans hb),?_,?_⟩
  · unfold Optimized at hw
    rwa [hK.eq_vol,hL.eq_vol,aligned_volume,aligned_volume] at hw
  · exact root_mono d (Tilt.nonneg μ _) ((le_volume μ _).trans_eq (aligned_sum_volume μ K L))

theorem A_of_B (b : TheoremB) : TheoremA := by
  intro n hn K L hk hl
  have he := chain volume (X:=Rn n)
    (by rw [finrank_euclideanSpace_fin]; exact hn.ne') hk.solid hl.solid
    (optimized_euclidean b hn (alignment volume hk.solid).toWindow (alignment volume hl.solid).toWindow)
  rw [finrank_euclideanSpace_fin] at he
  obtain ⟨h₁,h₂,h₃,h₄⟩ := he
  obtain ⟨hx,hxy,hmax⟩ := aligned_max volume hk.solid hl.solid
  obtain ⟨_,ha,hb⟩ := overlap_limits volume hk.1 hl.1 hk.2.2 hl.2.2
  refine ⟨hx,hxy,hmax,h₁,h₂.trans (h₃.trans h₄),?_,fun h => congrArg _ h⟩
  intro h
  exact le_antisymm (le_of_not_gt (fun hlt => (rhs_strict hn.ne' hx hlt ha hb).ne h)) hxy

theorem stability_of_B (b : TheoremB) : Stability := stability_of_A (A_of_B b)

end Paper
end
