module

public import Paper.Gauge
public import Paper.BallPart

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

namespace Gauge
omit [MeasurableSpace X] [BorelSpace X]
variable [Nontrivial X] {a b : ℝ} {x y u v : X}

/-! ## Differentiating the gauge of a body with a ball summand -/

def gradient (D : Set X) (x : X) := normalized D (normal D x)

theorem norm_control (hd : Window D) (h : Padded D a) (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖normal D x-normal D y‖ ≤ ‖project D x-project D y‖ / a :=
  h.lipschitz hd.toSolid (unit hd hx) (unit hd hy) (normal_spec hd hx).2 (normal_spec hd hy).2

theorem normal_cont (hd : Window D) (h : Padded D a) (hx : x ≠ 0) :
    ContinuousAt (normal D) x := by
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have hh := tendsto_iff_norm_sub_tendsto_zero.mp (continuous_project hd hx).tendsto
  have ht := hh.div_const a
  rw [zero_div] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall (fun _ => norm_nonneg _)
  filter_upwards [eventually_ne_nhds hx] with y hy
  exact norm_control hd h hy hx

theorem grad_cont (hd : Window D) (h : Padded D a) (hx : x ≠ 0) :
    ContinuousAt (gradient D) x :=
  ((hd.continuous.continuousAt.comp (normal_cont hd h hx)).inv₀
    (ht_pos hd (normal_ne hd hx)).ne').smul (normal_cont hd h hx)

theorem grad_member (hd : Window D) (hx : x ≠ 0) : gradient D x ∈ sectionOf D :=
  normal_mem hd (normal_ne hd hx)

theorem grad_upper (hd : Window D) (hx : x ≠ 0) (y : X) : ⟪gradient D x,y⟫ ≤ rate D y :=
  rate_le hd (grad_member hd hx) y

theorem pairing (hd : Window D) (hx : x ≠ 0) : ⟪gradient D x,x⟫ = rate D x := by
  have hh := (normal_spec hd hx).2.2
  rw [project,real_inner_smul_right,inv_mul_eq_div,div_eq_iff (rate_pos hd hx).ne'] at hh
  rw [gradient,normalized,real_inner_smul_left,hh,
    inv_mul_cancel_left₀ (ht_pos hd (normal_ne hd hx)).ne']

theorem remainder (hd : Window D) (hx : x ≠ 0) (hy : y ≠ 0) :
    |rate D y - rate D x - ⟪gradient D x,y-x⟫| ≤ ‖gradient D y-gradient D x‖ * ‖y-x‖ := by
  have h₁ := grad_upper hd hx y
  have h₂ := grad_upper hd hy x
  rw [inner_sub_right,pairing hd hx,abs_of_nonneg (by linarith)]
  apply le_trans _ (real_inner_le_norm _ _)
  rw [inner_sub_left,inner_sub_right,inner_sub_right,pairing hd hx,pairing hd hy]
  linarith

theorem derivative (hd : Window D) (h : Padded D a) (hx : x ≠ 0) :
    HasFDerivAt (rate D) (innerSL ℝ (gradient D x)) x := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have ht := tendsto_iff_norm_sub_tendsto_zero.mp (grad_cont hd h hx).tendsto
  filter_upwards [ht.eventually (gt_mem_nhds hε),eventually_ne_nhds hx] with y hy hn
  rw [innerSL_apply_apply,Real.norm_eq_abs]
  exact (remainder hd hx hn).trans (mul_le_mul_of_nonneg_right (le_of_lt hy) (norm_nonneg _))

theorem C1 (hd : Window D) (h : Padded D a) : ContDiffOn ℝ 1 (rate D) {x | x ≠ 0} := by
  rw [show (1:WithTop ℕ∞) = 0+1 by simp,contDiffOn_succ_iff_fderiv_of_isOpen
    (show IsOpen {x : X | x ≠ 0} from isOpen_ne_fun continuous_id continuous_const)]
  refine ⟨fun _ hx => (derivative hd h hx).differentiableAt.differentiableWithinAt,
    fun hf => by simp at hf,?_⟩
  rw [contDiffOn_zero]
  have hc : ContinuousOn (fun x => innerSL ℝ (gradient D x)) {x | x ≠ 0} :=
    fun x hx => ((innerSL ℝ).continuous.continuousAt.comp (grad_cont hd h hx)).continuousWithinAt
  exact hc.congr (fun x hx => (derivative hd h hx).fderiv)

theorem log_rate (hd : Window D) (h : Padded D a) (hx : x ≠ 0) :
    HasFDerivAt (fun z => Real.log (rate D z))
      (innerSL ℝ ((⟪normal D x,x⟫)⁻¹ • normal D x)) x := by
  have hh := (derivative hd h hx).log (rate_pos hd hx).ne'
  have he := (normal_spec hd hx).2.2
  rw [project,real_inner_smul_right] at he
  rw [gradient,normalized,← he,mul_inv,inv_inv] at hh
  convert hh using 1
  ext z
  simp only [smul_apply,smul_eq_mul,innerSL_apply_apply,real_inner_smul_left]
  rw [← mul_assoc,← mul_assoc,inv_mul_cancel₀ (rate_pos hd hx).ne',one_mul]

end Gauge

end Paper
end
