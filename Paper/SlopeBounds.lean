module

public import Paper.SlopeFiber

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

namespace Sections
open ConvexVol.Radial Metric SupportSets CutFamily
variable {P Q R : Set X} {s γ ε η a b α β r : ℝ} {N : ℕ} [NeZero N] {U : Rotation X N}
    {u x y z : X}

open WithLp Module
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {b₀ c₀ z₀ : Y} {v : X} {t : ℝ}

namespace Upper
variable (H : Upper X Y)
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

/-! ## Estimates on a chart with bounded slopes -/

variable {M : ℝ}

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem direction_norm (w : Y) : ‖H.direction w‖ ≤ ‖w‖ + 1 := by
  simpa only [direction,Frame.join,one_smul,H.F.emb.norm_map,H.normal.unit] using
    norm_add_le (H.F.emb w) H.e

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem direction_dist (v w : Y) : ‖H.direction v-H.direction w‖ = ‖v-w‖ := by
  rw [direction,direction,Frame.join,Frame.join,add_sub_add_right_eq_sub,← map_sub,
    H.F.emb.norm_map]

theorem slope_estimate (hu : 0 < ⟪u,H.e⟫) (hv : 0 < ⟪v,H.e⟫)
    (hn : ‖u‖ = 1) (h₁ : ‖H.slope u‖ ≤ M) (h₂ : ‖H.slope v‖ ≤ M) :
    ‖H.slope u-H.slope v‖ ≤ (M+1)*(M+2)*‖u-v‖ := by
  have hi : ⟪u,H.e⟫⁻¹ ≤ M+1 := by
    have hh := H.direction_norm (H.slope u)
    rw [H.direction_slope hu,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hu,hn,mul_one] at hh
    exact hh.trans (by linarith)
  have hd : |⟪v,H.e⟫-⟪u,H.e⟫| ≤ ‖u-v‖ := by
    rw [abs_sub_comm,← inner_sub_left]
    simpa only [H.normal.unit,mul_one] using abs_real_inner_le_norm (u-v) H.e
  have he : ⟪u,H.e⟫ • (H.direction (H.slope u)-H.direction (H.slope v)) =
      u-v + (⟪v,H.e⟫-⟪u,H.e⟫) • H.direction (H.slope v) := by
    rw [smul_sub,H.direction_slope hu,smul_inv_smul₀ hu.ne',sub_smul,H.direction_slope hv,
      smul_inv_smul₀ hv.ne']
    abel
  have hb := (norm_add_le (u-v) ((⟪v,H.e⟫-⟪u,H.e⟫) • H.direction (H.slope v))).trans
    (add_le_add_right (show ‖(⟪v,H.e⟫-⟪u,H.e⟫) • H.direction (H.slope v)‖ ≤ ‖u-v‖*(M+1) from by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul hd ((H.direction_norm _).trans (by linarith)) (norm_nonneg _) (norm_nonneg _)) _)
  rw [← he,norm_smul,Real.norm_eq_abs,abs_of_pos hu,H.direction_dist] at hb
  calc
    _ = ⟪u,H.e⟫⁻¹ * (⟪u,H.e⟫ * ‖H.slope u-H.slope v‖) := (inv_mul_cancel_left₀ hu.ne' _).symm
    _ ≤ (M+1)*(‖u-v‖+‖u-v‖*(M+1)) :=
      mul_le_mul hi hb (mul_nonneg hu.le (norm_nonneg _)) (by linarith [inv_pos.mpr hu])
    _ = _ := by ring

theorem graph_bound (hd : Solid D) (hb : b₀ ∈ H.base D) (hc : c₀ ∈ H.base D)
    (h₁ : ‖H.grad D b₀‖ ≤ M) (h₂ : ‖H.grad D c₀‖ ≤ M) :
    ‖H.graph D b₀-H.graph D c₀‖ ≤ (M+1)*‖b₀-c₀‖ := by
  have aux {b c : Y} (hx : b ∈ H.base D) (hy : c ∈ H.base D) (hn : ‖H.grad D b‖ ≤ M) :
      H.neg D b-H.neg D c ≤ M*‖b-c‖ := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hn (norm_nonneg (b-c)))
    apply le_trans _ (real_inner_le_norm _ _)
    have h := H.support hd hx (interior_subset hy)
    rw [← neg_sub b c,inner_neg_right] at h
    linarith only [h]
  have hh : |H.neg D c₀-H.neg D b₀| ≤ M*‖b₀-c₀‖ := by
    rw [abs_le]
    constructor
    · linarith only [aux hb hc h₁]
    rw [norm_sub_rev]
    exact aux hc hb h₂
  rw [graph,graph,Frame.join,Frame.join,add_sub_add_comm,← map_sub,← sub_smul,
    neg_sub_neg]
  apply (norm_add_le _ _).trans
  rw [H.F.emb.norm_map,norm_smul,Real.norm_eq_abs,H.normal.unit,mul_one]
  linarith only [hh]

end Upper

end Sections
end Paper
end
