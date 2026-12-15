module

public import Paper.Isotropy
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution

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

/-! ## Smooth radial probability densities on arbitrarily small balls -/

structure Density (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] where
  ρ : X → ℝ
  R : ℝ
  pos : 0 < R
  smooth : ContDiff ℝ ∞ ρ
  nonneg : 0 ≤ ρ
  at_zero : 0 < ρ 0
  vanishes : ∀ x, R ≤ ‖x‖ → ρ x = 0
  radial : ∀ x y, ‖x‖ = ‖y‖ → ρ x = ρ y
  mass : ∫ x, ρ x = 1

theorem density {r : ℝ} (hr : 0 < r) : ∃ χ : Density X, χ.R = r := by
  let B : ContDiffBump (0:ℝ) :=
    ⟨r^2/2,r^2,half_pos (by positivity),half_lt_self (by positivity)⟩
  let f : X → ℝ := fun x => B (‖x‖^2)
  have hs : ContDiff ℝ ∞ f := B.contDiff.comp (contDiff_norm_sq ℝ)
  have hn : 0 ≤ f := fun x => B.nonneg
  have hp : f 0 = 1 := by
    simp only [f,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    exact B.one_of_mem_closedBall (mem_closedBall_self B.rIn_pos.le)
  have hz (x : X) (hx : r ≤ ‖x‖) : f x = 0 := by
    apply B.zero_of_le_dist
    rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ hr.le hx 2
  have hc : HasCompactSupport f := HasCompactSupport.intro (isCompact_closedBall 0 r)
    fun x hx => hz x (le_of_not_ge (by simpa using hx))
  have hi : 0 < ∫ x, f x :=
    hs.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hc hn (hp.trans_ne one_ne_zero)
  refine ⟨⟨fun x => f x / ∫ y, f y,r,hr,hs.div_const _,fun x => div_nonneg (hn x) hi.le,
    div_pos (by rw [hp];norm_num) hi,fun x hx => by rw [hz x hx,zero_div],
    fun x y he => by simp only [f,he],?_⟩,rfl⟩
  rw [integral_div,div_self hi.ne']

namespace Density

variable (χ : Density X)

theorem compact : HasCompactSupport χ.ρ :=
  HasCompactSupport.intro (isCompact_closedBall 0 χ.R)
    fun x hx => χ.vanishes x (le_of_not_ge (by simpa using hx))

theorem integrable : Integrable χ.ρ :=
  χ.smooth.continuous.integrable_of_hasCompactSupport χ.compact

theorem weighted {f : X → ℝ} (hf : Continuous f) :
    Integrable (fun x => χ.ρ x * f x) :=
  (χ.smooth.continuous.mul hf).integrable_of_hasCompactSupport χ.compact.mul_right

theorem iso (E : X ≃ₗᵢ[ℝ] X) (x : X) : χ.ρ (E x) = χ.ρ x :=
  χ.radial _ _ (E.norm_map x)

/-- The support contribution of one smoothed, centered segment. -/
def bar (a w : X) := ∫ h, χ.ρ h * |⟪w,a+h⟫|

theorem bar_integrable (a w : X) : Integrable (fun h => χ.ρ h * |⟪w,a+h⟫|) :=
  χ.weighted (continuous_const.inner (continuous_const.add continuous_id)).abs

theorem bar_nonneg (a w : X) : 0 ≤ χ.bar a w :=
  integral_nonneg (fun h => mul_nonneg (χ.nonneg h) (abs_nonneg _))

theorem rotate (a w : X) (E : X ≃ₗᵢ[ℝ] X) :
    χ.bar a (E.symm w) = ∫ h, χ.ρ h * |⟪w,E (a+h)⟫| := by
  apply integral_congr_ae
  filter_upwards with h
  have hi := E.inner_map_map (E.symm w) (a+h)
  rw [LinearIsometryEquiv.apply_symm_apply] at hi
  rw [hi]

theorem bar_iso (a w : X) (E : X ≃ₗᵢ[ℝ] X) : χ.bar (E a) (E w) = χ.bar a w := by
  rw [bar,← E.measurePreserving.integral_comp
    E.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  simp_rw [χ.iso,← map_add,E.inner_map_map]
  rfl

theorem bar_height {a b w : X} (h : ⟪w,a⟫ = ⟪w,b⟫) : χ.bar a w = χ.bar b w := by
  simp only [bar,inner_add_right,h]

theorem bar_hom (a : X) : Hom (χ.bar a) := by
  intro r hr w
  simp only [bar,real_inner_smul_left,abs_mul,abs_of_nonneg hr,mul_left_comm (χ.ρ _) r,
    integral_const_mul]

theorem bar_subadd (a : X) : Pencil.subadd (χ.bar a) := by
  intro u v
  rw [bar,bar,bar,← integral_add (χ.bar_integrable a u) (χ.bar_integrable a v)]
  refine integral_mono (χ.bar_integrable a _) ((χ.bar_integrable a u).add
    (χ.bar_integrable a v)) (fun h => ?_)
  simp only [inner_add_left,← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (χ.nonneg h)

end Density

end Zonoid

end Paper
end
