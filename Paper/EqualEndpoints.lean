module

public import Paper.Blend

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

open Area
variable [Nontrivial X] {φ : X → ℝ} {A : Set X}

/-! ## Concavity, equal endpoints and the gain term -/

theorem blend_lower (b : TheoremB) (hk : Window K) (hl : Window L) (ht : t ∈ Ioo (0:ℝ) 1) :
    (1-t)*zroot K + t*zroot L ≤ zroot (blend K L t) := by
  rw [← zroot_scale K (sub_pos.mpr ht.2),← zroot_scale L ht.1]
  exact superadd b (hk.smul (sub_pos.mpr ht.2)) (hl.smul ht.1)

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] [Nontrivial X] in
theorem blend_combine (hk : Convex ℝ K) (L : Set X)
    (ht : t ∈ Icc (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1) :
    blend K (blend K L r) t = blend K L (t*r) := by
  rw [blend,blend,blend,smul_add_sets,smul_smul,smul_smul,← add_assoc,
    ← hk.add_smul (sub_nonneg.mpr ht.2) (mul_nonneg ht.1 (sub_nonneg.mpr hr.2)),
    show 1-t+t*(1-r) = 1-t*r by ring]

theorem blend_upper (b : TheoremB) (hk : Window K) (hl : Window L)
    (hm : normalLaw K ≤ normalLaw L) (hr : r ∈ Ioo (0:ℝ) 1) :
    zroot (blend K L r) ≤ zroot K := by
  have h₀ : (∫ u, ht L u ∂normalLaw K) ≤ d := by
    rw [← normalization hl]
    exact integral_mono_measure hm (Eventually.of_forall (ht_nonneg hl)) (normal_int hl hl.continuous)
  let m := zroot K * (((∫ u, ht L u ∂normalLaw K) - d) * (d:ℝ)⁻¹)
  have hm' : m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (zroot_pos hk).le
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₀) (by positivity))
  let c := (zroot (blend K L r) - zroot K) / r
  have hd : HasDerivAt (fun t => zroot K + t*c) c 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const c).const_add (zroot K))
  have he : 0 ≤ m-c := by
    refine right_min_deriv ((blend_deriv hk hl).sub hd.hasDerivWithinAt) ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr.1)] with t ht ht'
    have ht₀ : 0 < t := ht
    have ht₁ : t/r ∈ Ioo (0:ℝ) 1 := ⟨div_pos ht₀ hr.1,(div_lt_one hr.1).mpr ht'⟩
    have h := blend_lower b hk (blend_window hk hl (Ioo_subset_Icc_self hr)) ht₁
    rw [blend_combine hk.convex L (Ioo_subset_Icc_self ht₁) (Ioo_subset_Icc_self hr),
      div_mul_cancel₀ t hr.1.ne'] at h
    simp only [Pi.sub_apply,blend_zero K hl.ne,zero_mul,add_zero,sub_self,sub_nonneg]
    convert h using 1
    unfold c
    ring
  apply sub_nonpos.mp
  exact ((div_le_iff₀ hr.1).mp ((sub_nonneg.mp he).trans hm')).trans_eq (zero_mul _)

theorem constant_blend (b : TheoremB) (hk : Window K) (hl : Window L)
    (hm : normalLaw K ≤ normalLaw L) (he : zroot K = zroot L) (hr : r ∈ Ioo (0:ℝ) 1) :
    zroot (blend K L r) = zroot K := by
  apply (blend_upper b hk hl hm hr).antisymm
  have h := blend_lower b hk hl hr
  rwa [← he,← add_mul,sub_add_cancel,one_mul] at h

theorem coincide (b : TheoremB) (hk : Window K) (hl : Window L)
    (hm : normalLaw K ≤ normalLaw L) (he : zroot K = zroot L) : K = L := by
  have h := constant_blend b hk hl hm he (show (1/2:ℝ) ∈ Ioo (0:ℝ) 1 by constructor <;> norm_num)
  rw [blend,show (1:ℝ)-1/2 = 1/2 by norm_num,← smul_add_sets,
    zroot_scale (K+L) (by norm_num : (0:ℝ)<1/2)] at h
  have hd := (Module.finrank_pos (R:=ℝ) (M:=X)).ne'
  have hi := psi_pos volume (hk.inter hl)
  have hg := rhs_gain d (psi_pos volume hk) (psi_pos volume hl) hi
  have hw := optimized b hd hk hl
  unfold Optimized at hw
  have hz : zroot (K ∩ L) = zroot K := by
    have hq : (zroot K - zroot (K ∩ L))^2 / zroot (K ∩ L) ≤ 0 := by
      change _ - zroot K - zroot L = (zroot K-zroot (K ∩ L))*(zroot L-zroot (K ∩ L))/zroot (K ∩ L) at hg
      rw [← he,← pow_two] at hg
      rw [← hg]
      change _ ≤ zroot (K+L) at hw
      linarith
    have hp := ((div_le_iff₀ (zroot_pos (hk.inter hl))).mp hq).trans_eq (zero_mul _)
    nlinarith
  have h₁ := congrArg (fun a : ℝ => a^d) hz
  have h₂ := congrArg (fun a : ℝ => a^d) (hz.trans he)
  rw [zroot_power (hk.inter hl),zroot_power hk] at h₁
  rw [zroot_power (hk.inter hl),zroot_power hl] at h₂
  exact (psi_rigid (hk.inter hl) hk inter_subset_left h₁).symm.trans
    (psi_rigid (hk.inter hl) hl inter_subset_right h₂)

end Equality

end Paper
end
