module

public import Paper.InwardPoints
public import Paper.RotateBoundary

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

namespace Collar
open Metric ConvexVol.Radial
open scoped ContDiff
variable {N : ℕ} [NeZero N] {U : Rotation X N} {x y c : X} {r a b ε : ℝ}
    {S : Set X} {f : X → ℝ}
omit [MeasurableSpace X] [BorelSpace X]

/-! ## The regular function from the two radial graphs -/

def height (K L : Set X) (x : X) := Real.log (rate K x) - Real.log (rate L x)

theorem positive (hk : Window K) (hl : Window L) (hn : x ≠ 0) :
    0 < height K L x ↔ rate L x < rate K x := by
  rw [height,sub_pos,Real.log_lt_log_iff (rate_pos hl hn) (rate_pos hk hn)]

theorem nonneg (hk : Window K) (hl : Window L) (hn : x ≠ 0) :
    0 ≤ height K L x ↔ rate L x ≤ rate K x := by
  rw [height,sub_nonneg,Real.log_le_log_iff (rate_pos hl hn) (rate_pos hk hn)]

theorem closed_patch (hk : Window K) (hl : Window L) :
    patch (height K L) = sphere 0 1 ∩ {x | rate L x ≤ rate K x} := by
  ext x
  simp only [patch,mem_ofPred_eq,mem_inter_iff,mem_sphere_zero_iff_norm]
  exact and_congr_right fun hx => nonneg hk hl (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero))

theorem compact (hk : Window K) (hl : Window L) : IsCompact (patch (height K L)) := by
  rw [closed_patch hk hl]
  exact (isCompact_sphere _ _).inter_right (isClosed_le (rate_continuous hl) (rate_continuous hk))

theorem regular_height [Nontrivial X] (hk : Window K) (hl : Window L) (ha : Padded K a)
    (hb : Padded L b) (ht : Transverse K L) : Regular (height K L) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    have hn := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
    have hm : {y | y ≠ 0} ∈ 𝓝 x := eventually_ne_nhds hn
    exact (((Gauge.C1 hk ha).contDiffAt hm).log (rate_pos hk hn).ne').sub
      (((Gauge.C1 hl hb).contDiffAt hm).log (rate_pos hl hn).ne')
  · intro x hx he
    have hn := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
    have he' := le_antisymm (le_of_not_gt (mt (positive hk hl hn).mpr (by simp [he])))
      ((nonneg hk hl hn).mp he.ge)
    obtain ⟨v,_,hv,hd⟩ := Gauge.regular_value hk hl ha hb ht hx he'
    have hu : height K L = (fun z => -(Real.log (rate L z) - Real.log (rate K z))) := by
      ext z
      rw [height,neg_sub]
    refine ⟨-v,?_⟩
    have hh : HasFDerivAt (height K L) (-(innerSL ℝ v)) x := by
      rw [hu]
      exact hd.neg
    rw [hh.fderiv,neg_apply,map_neg,neg_neg,innerSL_apply_apply]
    exact hv
  intro x hx
  have hp := inv_pos.mpr (norm_pos_iff.mpr hx)
  rw [height,height,rate_hom hk hp.le,rate_hom hl hp.le,
    Real.log_mul hp.ne' (rate_pos hk hx).ne',Real.log_mul hp.ne' (rate_pos hl hx).ne']
  ring

theorem rotate_rate [Nontrivial X] (h : U.Invariant D) (hd : Window D) (g : ZMod N) (x : X) :
    rate D (U.move g x) = rate D x := by
  by_cases hx : x = 0
  · simp [hx]
  have hy := (U.move g).map_ne_zero_iff.mpr hx
  have hh (t : ℝ) (ht : 0 < t) : rate D (U.move g x) ≤ t ↔ rate D x ≤ t := by
    rw [rate_le_iff hd ht,rate_le_iff hd ht,(h.smul t).iff]
  exact le_antisymm ((hh _ (rate_pos hd hx)).mpr le_rfl) ((hh _ (rate_pos hd hy)).mp le_rfl)

theorem invariant [Nontrivial X] (h : Candidate U K L) (hk : Window K) (hl : Window L) (g : ZMod N) (x : X) :
    height K L (U.move g x) = height K L x := by
  rw [height,height,rotate_rate h.invL hk,rotate_rate h.invR hl]

end Collar
end Paper
end
