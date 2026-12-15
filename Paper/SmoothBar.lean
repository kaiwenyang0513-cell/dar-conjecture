module

public import Paper.RadialBump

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

namespace Zonoid
open Metric SupportSets
open scoped ContDiff Convolution

namespace Density

variable (χ : Density X)

theorem bound (a w : X) : χ.bar a w ≤ ‖w‖*(‖a‖+χ.R) := by
  have h := integral_mono (χ.bar_integrable a w) (χ.integrable.mul_const (‖w‖*(‖a‖+χ.R)))
    (fun x => show χ.ρ x * |⟪w,a+x⟫| ≤ χ.ρ x * (‖w‖*(‖a‖+χ.R)) from by
      rcases le_total χ.R ‖x‖ with hx|hx
      · rw [χ.vanishes x hx,zero_mul,zero_mul]
      apply mul_le_mul_of_nonneg_left _ (χ.nonneg x)
      exact (abs_real_inner_le_norm w (a+x)).trans (mul_le_mul_of_nonneg_left
        ((norm_add_le a x).trans (add_le_add_right hx _)) (norm_nonneg _)))
  rwa [integral_mul_const,χ.mass,one_mul] at h

theorem continuous : Continuous (fun p : X × X => χ.bar p.1 p.2) := by
  let f := fun (p : X × X) (h : X) => χ.ρ h * |⟪p.2,p.1+h⟫|
  have hf : Continuous f.uncurry := (χ.smooth.continuous.comp continuous_snd).mul
    ((continuous_fst.snd.inner (continuous_fst.fst.add continuous_snd)).abs)
  have he (p : X × X) : χ.bar p.1 p.2 = ∫ x in closedBall (0:X) χ.R, f p x := by
    apply (setIntegral_eq_integral_of_forall_compl_eq_zero _).symm
    intro x hx
    simp only [χ.vanishes x (le_of_not_ge (by simpa using hx)),zero_mul]
  simp_rw [he]
  exact continuous_parametric_integral_of_continuous hf (isCompact_closedBall _ _)

open ContinuousLinearMap

/-- With a fixed normal, smoothing in the center is a convolution. -/
theorem smooth_center (w : X) : ContDiff ℝ ∞ (fun a => χ.bar a w) := by
  let g : X → ℝ := fun x => |⟪w,x⟫|
  have hg : Continuous g := (continuous_const.inner continuous_id).abs
  have he : (fun a => χ.bar a w) = χ.ρ ⋆[lsmul ℝ ℝ, volume] g := by
    funext a
    rw [bar,convolution_def,← integral_neg_eq_self (fun h => χ.ρ h * |⟪w,a+h⟫|) volume]
    simp only [g,lsmul_apply,smul_eq_mul,sub_eq_add_neg,fun h => χ.radial (-h) h (norm_neg h)]
  rw [he]
  exact χ.compact.contDiff_convolution_left _ χ.smooth hg.locallyIntegrable

/-- Radial symmetry allows a rotation to one fixed direction. The rotated
center enters the convolution only through its component in that direction. -/
theorem rotate_formula {u : X} (hu : ‖u‖ = 1) (a : X) {w : X} (hw : w ≠ 0) :
    χ.bar a w = ‖w‖ * χ.bar ((⟪w,a⟫/‖w‖) • u) u := by
  have ht : ‖w‖ = ‖‖w‖ • u‖ := by rw [norm_smul,Real.norm_eq_abs,abs_norm,hu,mul_one]
  let E := (ℝ ∙ (w - ‖w‖ • u))ᗮ.reflection
  have he : E w = ‖w‖ • u := Submodule.reflection_sub ht
  rw [← χ.bar_iso a w E,he,χ.bar_hom _ _ (norm_nonneg _)]
  congr 1
  apply χ.bar_height
  have hi := E.inner_map_map w a
  rw [he,real_inner_smul_left] at hi
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,hu,one_pow,mul_one]
  exact (eq_div_iff (norm_ne_zero_iff.mpr hw)).mpr ((mul_comm _ _).trans hi)

theorem smooth_normal (a : X) {w : X} (hw : w ≠ 0) :
    ContDiffAt ℝ ∞ (χ.bar a) w := by
  let : Nontrivial X := ⟨⟨_,_,hw⟩⟩
  obtain ⟨u,hu⟩ := (show (sphere (0:X) 1).Nonempty from NormedSpace.sphere_nonempty.mpr zero_le_one)
  have h₁ : ContDiffAt ℝ ∞ (fun x : X => ‖x‖) w := contDiffAt_id.norm ℝ hw
  have h₂ : ContDiffAt ℝ ∞ (fun x : X => (⟪x,a⟫/‖x‖) • u) w :=
    ((contDiffAt_id.inner ℝ contDiffAt_const).div h₁ (norm_ne_zero_iff.mpr hw)).smul contDiffAt_const
  refine (h₁.mul ((χ.smooth_center u).contDiffAt.comp w h₂)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hw] with y hy
  exact χ.rotate_formula (mem_sphere_zero_iff_norm.mp hu) a hy

theorem isotropic [Nontrivial X] : ∃ c : ℝ, 0 < c ∧ ∀ w : X, χ.bar 0 w = ‖w‖ * c := by
  obtain ⟨u,hu⟩ := (show (sphere (0:X) 1).Nonempty from NormedSpace.sphere_nonempty.mpr zero_le_one)
  have hu' := mem_sphere_zero_iff_norm.mp hu
  have hn := norm_ne_zero_iff.mp (hu'.trans_ne one_ne_zero)
  have h₁ : ∀ᵐ x : X, ⟪u,x⟫ ≠ 0 :=
    measure_eq_zero_iff_ae_notMem.mp (Graphs.hyperplane_null volume u hn 0)
  have hv : {x : X | 0 < χ.ρ x}.Nonempty := ⟨0,χ.at_zero⟩
  have hp := (isOpen_lt continuous_const χ.smooth.continuous).measure_pos volume hv
  obtain ⟨x,ht,hx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hp.ne' (ae_restrict_of_ae h₁)
  refine ⟨χ.bar 0 u,?_,fun w => ?_⟩
  · exact (χ.smooth.continuous.mul
      (continuous_const.inner (continuous_const.add continuous_id)).abs)
      |>.integral_pos_of_hasCompactSupport_nonneg_nonzero χ.compact.mul_right
        (fun z => mul_nonneg (χ.nonneg z) (abs_nonneg _))
        (x:=x) (mul_ne_zero (ne_of_gt ht) (abs_ne_zero.mpr (by simpa using hx)))
  rcases eq_or_ne w 0 with rfl|hw
  · rw [(χ.bar_hom _).zero,norm_zero,zero_mul]
  simpa using χ.rotate_formula hu' 0 hw

end Density

end Zonoid

end Paper
end
