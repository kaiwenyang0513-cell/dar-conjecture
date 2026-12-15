module

public import Paper.WeightedNecessity
public import Paper.ModelValues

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

open ConvexVol.Radial Metric SupportSets CutFamily

namespace Equality
open Scalar Real
variable {s r t : ℝ} {f g : X → ℝ} {P Q : Set X}

/-! ## Equality in either of the two unweighted bounds -/

variable [Nontrivial X]

theorem ordinary_necessary (H : TheoremB) (hk : Solid K) (hl : Solid L)
    (he : root d (volume.real (K+L)) =
        rhs d (volume.real K) (volume.real L) (alignedOverlap volume K L) ∨
      root d (volume.real (K+L)) =
        rhs d (volume.real K) (volume.real L) (overlap volume K L)) :
    Model true (align volume K) (align volume L) := by
  have hK := alignment volume hk
  have hL := alignment volume hl
  have hd : d ≠ 0 := Module.finrank_pos.ne'
  obtain ⟨h₀,h₁,h₂,h₃⟩ := chain volume hd hk hl (optimized H hd hK.toWindow hL.toWindow)
  have hv := he.elim (fun h => h.le) (fun h => h.trans_le h₀)
  apply centered_model (μ:=volume) _ ((zero_center_iff volume hK.toSolid).mpr hK.mean)
  apply weighted_necessary H hK.toWindow hL.toWindow
  rw [hK.eq_vol,hL.eq_vol,aligned_volume,aligned_volume]
  exact (h₃.trans (hv.trans h₁)).antisymm h₂

omit [Nontrivial X] in
theorem both_centered (hk : Centered μ K) (hl : Centered μ L) (h : Model true K L) :
    Paper.center μ (K ∩ L) = 0 ∧ Paper.center μ (K+L) = 0 := by
  have hd (D : Set X) (hD : Window D) (he : psi μ D = μ.real D) (t : ℝ) (ht : 0 < t) :
      Paper.center μ (t • D) = 0 := by
    rw [← psi_eq_volume_iff μ (hD.smul ht),Tilt.scale μ _ ht,scaled_volume μ _ ht.le,he]
  rcases h with ⟨a,ha,he⟩|⟨E,F,U,W,r,hc,_,_,hr,hr',hu,hw,rfl,rfl⟩
  · constructor
    · rcases nested hk.toWindow hl.toWindow ha he with h|h
      · rw [inter_eq_self_of_subset_left h]
        exact (zero_center_iff μ hk.toSolid).mpr hk.mean
      rw [inter_eq_self_of_subset_right h]
      exact (zero_center_iff μ hl.toSolid).mpr hl.mean
    rw [he,add_dilate hk.convex ha.le]
    exact hd _ hk.toWindow hk.eq_vol _ (by positivity)
  have hm := hd (U+W) (window_join hc hu hw) (centered_join_volume μ hc hu hw)
  rw [product_inter hc hu hw ⟨hr,hr'.le⟩,product_sum hu hw hr.le]
  exact ⟨hm _ hr,hm _ (by positivity)⟩

theorem ordinary_sufficient (hk : Solid K) (hl : Solid L)
    (h : Model true (align volume K) (align volume L)) :
    root d (volume.real (K+L)) = rhs d (volume.real K) (volume.real L) (alignedOverlap volume K L) ∧
    root d (volume.real (K+L)) = rhs d (volume.real K) (volume.real L) (overlap volume K L) ∧
    Paper.center volume (align volume K ∩ align volume L) = 0 ∧
    Paper.center volume (align volume K + align volume L) = 0 := by
  have hK := alignment volume hk
  have hL := alignment volume hl
  have hh := h.ordinary volume Module.finrank_pos.ne' hK.toWindow hL.toWindow
  rw [aligned_sum_volume,aligned_volume,aligned_volume] at hh
  have hm := h.maximal volume hK.toWindow hL.toWindow
  rw [align,align,overlap_translate] at hm
  exact ⟨hh,by rw [hm];exact hh,both_centered hK hL h⟩

end Equality

end Paper
end
