module

public import Paper.Uniqueness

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

open Metric
namespace John
omit [MeasurableSpace X] [BorelSpace X]

/-! ## The outer bound in John's theorem

For a point R u in the normalized body the trial ellipsoid has center
b u, longitudinal radius 1+b and transverse radius 1-t, where
b=(R-1)(t-t²/2). Its determinant has right derivative R-d at zero.
-/

def k (t : ℝ) := t - t^2/2

theorem k_range {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 ≤ k t ∧ 2*k t < 1 := by
  unfold k
  obtain ⟨ha,hb⟩ := ht
  constructor <;> nlinarith [sq_pos_of_pos (sub_pos.mpr hb)]

theorem growth {m : ℕ} (hm : 0 < m) {R : ℝ} (hr : (m:ℝ) < R) :
    ∃ t ∈ Ioo (0:ℝ) 1, 1 < (1+(R-1)*k t)*(1-t)^(m-1) := by
  let f := fun t : ℝ => (1+(R-1)*k t)*(1-t)^(m-1)
  have hi := hasDerivAt_id' (0:ℝ)
  have hk : HasDerivAt k 1 0 := by
    simpa [k] using! hi.sub ((hi.pow 2).div_const 2)
  have hf : HasDerivAt f (R-m) 0 := by
    convert ((hk.const_mul (R-1)).const_add 1).mul ((hi.const_sub 1).pow (m-1)) using 1
    simp [k,Nat.cast_sub hm]
  have hn : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t⁻¹ • (f (0+t)-f 0) :=
    hf.tendsto_slope_zero_right.eventually (lt_mem_nhds (sub_pos.mpr hr))
  obtain ⟨t,ht,he⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo (0:ℝ) 1 from
    Ioo_mem_nhdsGT zero_lt_one).and hn).exists
  rw [zero_add,smul_eq_mul,show f 0 = 1 by simp [f,k]] at he
  exact ⟨t,ht,sub_pos.mp (pos_of_mul_pos_right he (inv_pos.mpr ht.1).le)⟩

omit [FiniteDimensional ℝ X] in
theorem residual_norm {u x : X} (hu : ‖u‖ = 1) (hx : ‖x‖ ≤ 1) (t : ℝ) :
    let w := k t * (1+⟪u,x⟫)
    ‖(1-t) • x + (t*⟪u,x⟫-w) • u‖^2 ≤ (1-w)^2 := by
  intro w
  rw [norm_add_sq_real,norm_smul,norm_smul,hu,mul_one,mul_pow,Real.norm_eq_abs,
    Real.norm_eq_abs,sq_abs,sq_abs,real_inner_smul_left,real_inner_smul_right,real_inner_comm u x]
  have hl : ‖x‖^2 ≤ 1 := by nlinarith [norm_nonneg x]
  have he : (1-t)^2*1+2*((1-t)*((t*⟪u,x⟫-w)*⟪u,x⟫))+(t*⟪u,x⟫-w)^2 = (1-w)^2 := by
    unfold w k; ring
  rw [← he]
  exact add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left hl (sq_nonneg _)) _) _

omit [FiniteDimensional ℝ X] in
theorem Position.mix (h : Position D) {y z : X} {w : ℝ}
    (hw : 0 ≤ w) (hw' : w < 1) (hy : y ∈ D) (hz : ‖z‖^2 ≤ (1-w)^2) :
    z + w • y ∈ D := by
  have hp := sub_pos.mpr hw'
  have hb : ‖(1-w)⁻¹ • z‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_le_iff₀ hp,mul_one]
    exact le_of_sq_le_sq hz hp.le
  have hm := h.convex (h.ball _ hb) hy hp.le hw (sub_add_cancel _ _)
  rwa [smul_inv_smul₀ hp.ne'] at hm

omit [FiniteDimensional ℝ X] in
theorem Position.trial (h : Position D) {R t : ℝ} {u : X} (hu : ‖u‖ = 1)
    (hy : R • u ∈ D) (ht : t ∈ Ioo (0:ℝ) 1) :
    Fits D (((R-1)*k t) • u) (stretch u (1+(R-1)*k t) (1-t)) := by
  intro x hx
  obtain ⟨hl,hr⟩ := component_bounds hu hx
  obtain ⟨hk,hk'⟩ := k_range ht
  have hw : k t*(1+⟪u,x⟫) < 1 := by nlinarith
  have hm := h.mix (mul_nonneg hk (show 0 ≤ 1+⟪u,x⟫ by linarith)) hw hy
    (residual_norm hu hx t)
  rw [stretch_apply]
  convert hm using 1
  module

theorem Position.bound (h : Position D) (hd : 0 < d) {y : X} (hy : y ∈ D) :
    ‖y‖ ≤ (d:ℝ) := by
  by_contra! hR
  have hn : 0 < ‖y‖ := lt_trans (Nat.cast_pos.mpr hd) hR
  let u := ‖y‖⁻¹ • y
  have hu : ‖u‖ = 1 := norm_smul_inv_norm (𝕜:=ℝ) (norm_pos_iff.mp hn)
  have he : ‖y‖ • u ∈ D := by rwa [show ‖y‖ • u = y from smul_inv_smul₀ hn.ne' _]
  obtain ⟨t,ht,hm⟩ := growth hd hR
  have hle := h.maximal _ _ (h.trial hu he ht)
  rw [det_stretch hu] at hle
  exact hm.not_ge ((le_abs_self _).trans hle)

end John

end Paper
end
