module

public import Paper.Curvature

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

namespace Plane

/-! ## The homogeneous extension restricted to a line missing zero

We take the line x+t y with x and y orthogonal unit vectors. Its
distance from the origin is one, so the transverse component of its
unit speed is 1/R. The restricted second derivative is (b''+b)/R³.
-/

open Real

def R (t : ℝ) := √(1+t^2)
def along (b : ℝ → ℝ) (t : ℝ) := R t * b (arctan t)
def slopeLine (b : ℝ → ℝ) (t : ℝ) :=
  (t*b (arctan t) + deriv b (arctan t)) / R t

theorem radius_pos (t : ℝ) : 0 < R t := Real.sqrt_pos_of_pos (by positivity)
theorem radius_sq (t : ℝ) : R t ^ 2 = 1+t^2 := Real.sq_sqrt (by positivity)

theorem radius_deriv (t : ℝ) : HasDerivAt R (t / R t) t := by
  have h := (((hasDerivAt_id' t).pow 2).const_add 1).sqrt (by dsimp;positivity)
  convert h using 1
  · rfl
  simp only [R,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,Pi.pow_apply]
  ring

theorem theta_deriv (t : ℝ) : HasDerivAt arctan (1 / R t^2) t := by
  rw [radius_sq]
  exact Real.hasDerivAt_arctan t

variable {b : ℝ → ℝ}

theorem along_deriv (hb : ContDiff ℝ 2 b) (t : ℝ) :
    HasDerivAt (along b) (slopeLine b t) t := by
  have ha := ((c2_diff hb).1 (arctan t)).hasDerivAt.comp t (theta_deriv t)
  have hp := radius_pos t
  convert (radius_deriv t).mul ha using 1
  · rfl
  simp only [slopeLine,Function.comp_apply]
  field_simp

theorem slope_deriv (hb : ContDiff ℝ 2 b) (t : ℝ) :
    HasDerivAt (slopeLine b) ((deriv (deriv b) (arctan t)+b (arctan t))/R t^3) t := by
  obtain ⟨hd,hd'⟩ := c2_diff hb
  have hi := (hd (arctan t)).hasDerivAt.comp t (theta_deriv t)
  have hj := (hd' (arctan t)).hasDerivAt.comp t (theta_deriv t)
  have hn := ((hasDerivAt_id' t).mul hi).add hj
  have hp := radius_pos t
  convert hn.div (radius_deriv t) hp.ne' using 1
  · rfl
  simp only [Function.comp_apply,Pi.add_apply,Pi.mul_apply]
  field_simp
  linear_combination -b (arctan t) * (radius_sq t)

theorem transverse (hb : ContDiff ℝ 2 b) (t : ℝ) :
    deriv (deriv (along b)) t = (deriv (deriv b) (arctan t)+b (arctan t))/R t^3 := by
  rw [show deriv (along b) = slopeLine b from funext fun s => (along_deriv hb s).deriv]
  exact (slope_deriv hb t).deriv

theorem line_convex (hb : ContDiff ℝ 2 b) (hc : ∀ θ, 0 ≤ deriv (deriv b) θ + b θ) :
    ConvexOn ℝ univ (along b) := by
  have hd : Differentiable ℝ (along b) := fun t => (along_deriv hb t).differentiableAt
  have hd' : Differentiable ℝ (deriv (along b)) := by
    rw [show deriv (along b) = slopeLine b from funext fun s => (along_deriv hb s).deriv]
    exact fun t => (slope_deriv hb t).differentiableAt
  apply convexOn_univ_of_deriv2_nonneg hd hd'
  intro t
  change 0 ≤ deriv (deriv (along b)) t
  rw [transverse hb]
  exact div_nonneg (hc _) (pow_pos (radius_pos _) _).le

theorem limit_convex (hc : CircularConvex b) (hb : UniformContinuous b) :
    ConvexOn ℝ univ (along b) := by
  have h (t : ℝ) : Tendsto (fun n => along (smooth n b) t) atTop (𝓝 (along b t)) :=
    ((smooth_uniform hb).tendsto_at (arctan t)).const_mul (R t)
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b' ha hb' hab
  exact le_of_tendsto_of_tendsto' (h _) (((h x).const_mul a).add ((h y).const_mul b'))
    (fun n => (line_convex (smooth_C2 n hb.continuous)
      (smooth_curvature hc hb.continuous n)).2 (mem_univ _) (mem_univ _) ha hb' hab)

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem homogeneous_line {H : X → ℝ} (h : Hom H) (x y : X) :
    along (fun θ => H (circle x y θ)) = fun t : ℝ => H (x+t • y) := by
  ext t
  rw [along,← h _ (radius_pos t).le,circle,cos_arctan,sin_arctan,smul_add,smul_smul,smul_smul]
  have hp := radius_pos t
  change H ((R t * (1/R t)) • x + (R t * (t/R t)) • y) = _
  rw [mul_one_div_cancel hp.ne',mul_div_cancel₀ _ hp.ne',one_smul]

theorem Pair.line [Nontrivial X] {x y : X} {p : ℝ} (hp : Pair x y) (hn : d = 2)
    (hk : Window K) (hd : Window D) (hc : Dominates K D p) :
    ConvexOn ℝ univ (fun t : ℝ => diff K D p (x+t • y)) := by
  have h := limit_convex (angular hp hn hk hd hc)
    (hp.uniform (diff_cont hk.toSolid hd.toSolid p))
  rwa [homogeneous_line (diff_hom hk.toSolid hd.toSolid p)] at h

end Plane

end Paper
end
