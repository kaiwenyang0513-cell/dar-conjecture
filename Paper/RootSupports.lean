module

public import Paper.FacetBrunn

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

namespace Area
open Scalar
variable {m : ℕ} {a b c t s : ℝ}

/-! ## Supporting planes of the concave homogeneous root sum

For Jensen on a cell we use the equivalent description as the
infimum of linear functions. It includes both zero-mass endpoints. -/

def joinMass (m : ℕ) (a b : ℝ) := (root m a + root m b)^m

def cost (m : ℕ) (t : ℝ) := t * (t⁻¹)^m

theorem cost_nonneg (m : ℕ) (ht : 0 ≤ t) : 0 ≤ cost m t :=
  mul_nonneg ht (pow_nonneg (inv_nonneg.mpr ht) _)

theorem cost_eq (hm : 0 < m) (ha : 0 ≤ a) (t : ℝ) :
    cost m t * a = t * (t⁻¹ * root m a)^m := by
  rw [cost,mul_pow,root_pow hm.ne' ha,mul_assoc]

theorem join_nonneg (m : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ joinMass m a b :=
  pow_nonneg (add_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)) _

theorem join_support (hm : 0 < m) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : t ∈ Ioo (0:ℝ) 1) :
    joinMass m a b ≤ cost m t*a + cost m (1-t)*b := by
  have hs := sub_pos.mpr ht.2
  have hx := mul_nonneg (inv_pos.mpr ht.1).le (show 0 ≤ root m a from Real.rpow_nonneg ha _)
  have hy := mul_nonneg (inv_pos.mpr hs).le (show 0 ≤ root m b from Real.rpow_nonneg hb _)
  have h := (convexOn_pow (𝕜:=ℝ) m).2 (mem_Ici.mpr hx) (mem_Ici.mpr hy)
    ht.1.le hs.le (add_sub_cancel _ _)
  simp only [smul_eq_mul,mul_inv_cancel_left₀ ht.1.ne',mul_inv_cancel_left₀ hs.ne'] at h
  rwa [cost_eq hm ha,cost_eq hm hb,joinMass]

theorem join_lower (hm : 0 < m) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ t ∈ Ioo (0:ℝ) 1, c ≤ cost m t*a + cost m (1-t)*b) : c ≤ joinMass m a b := by
  by_contra! he
  have hc := (join_nonneg m ha hb).trans_lt he
  let w := root m c
  have hw : 0 < w := root_pos m hc
  have ha' : 0 ≤ root m a := Real.rpow_nonneg ha _
  have hb' : 0 ≤ root m b := Real.rpow_nonneg hb _
  have hh : root m a + root m b < w := by
    have hl := root_strict hm.ne' (join_nonneg m ha hb) he
    rwa [joinMass,pow_root hm.ne' (add_nonneg ha' hb')] at hl
  obtain ⟨t,ht,ht'⟩ := exists_between
    (show root m a/w < 1-root m b/w by rw [lt_sub_iff_add_lt,← add_div,div_lt_one hw];exact hh)
  have hp := (div_nonneg ha' hw.le).trans_lt ht
  have hq := ht'.trans_le (sub_le_self _ (div_nonneg hb' hw.le))
  have hs := sub_pos.mpr hq
  have aux {a t : ℝ} (hu : 0 ≤ a) (ht : 0 < t) (h : root m a / w < t) :
      cost m t * a < t * c := by
    have hr : t⁻¹ * root m a < w := by rw [inv_mul_lt_iff₀ ht]; exact (div_lt_iff₀ hw).mp h
    have hn := pow_lt_pow_left₀ hr (mul_nonneg (inv_pos.mpr ht).le
      (show 0 ≤ root m a from Real.rpow_nonneg hu _)) hm.ne'
    rw [show w^m = c from root_pow hm.ne' hc.le] at hn
    rw [cost_eq hm hu]
    exact mul_lt_mul_of_pos_left hn ht
  have hu := add_lt_add (aux ha hp ht) (aux hb hs (by linarith only [ht']))
  linarith only [h t ⟨hp,hq⟩,hu]

end Area

end Paper
end
