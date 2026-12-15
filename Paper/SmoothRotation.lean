module

public import Paper.RotationMoments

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

open TopologicalSpace
omit [MeasurableSpace X] [BorelSpace X]

namespace Rotations
open scoped ContDiff

variable {I : Type*} [Fintype I] (b : OrthonormalBasis I ℝ X)
    {g h : GroupOf X} {f : GroupOf X → ℝ}

/-! ## Smoothness away from the origin by a moving rotation -/

theorem smooth_moment (A : X → I → X) (ha : ∀ i, ContDiffAt ℝ ∞ (fun y => A y i) x)
    (n : ℕ) (hf : Continuous f) : ContDiffAt ℝ ∞ (fun y => moment b (A y) n f) x := by
  induction n generalizing f with
  | zero =>
    simp only [moment,pow_zero,one_mul]
    exact contDiffAt_const
  | succ n ih =>
    simp_rw [moment_succ b _ n hf]
    apply (contDiffAt_const.mul (ih hf)).add
    apply ContDiffAt.sum
    intro i _
    apply ContDiffAt.sum
    intro j _
    exact ((ha i).inner ℝ contDiffAt_const).mul (ih ((continuous_const.inner
      (act_cont.clm_apply continuous_const)).mul hf))

def avg (n : ℕ) (F : X → ℝ) (x : X) :=
  (mass b n)⁻¹ * ∫ g, weight b g ^ n * F (act g⁻¹ x) ∂law X

variable {F : X → ℝ}

theorem shifted_avg (hF : Hom F) (hu : ‖u‖ = 1)
    (hy : y - -(‖y‖ • u) ≠ 0) (n : ℕ) :
    avg b n F y = (mass b n)⁻¹ *
      (‖y‖ * moment b (fun i => turn u y (b i)) n (fun g => F (act g⁻¹ u))) := by
  obtain ⟨h,ht,he⟩ := turn_rotation hu hy
  unfold avg moment
  rw [← integral_mul_left_eq_self _ h⁻¹,← integral_const_mul (r:=‖y‖)]
  congr 1
  apply integral_congr_ae
  filter_upwards with g
  rw [shift,mul_inv_rev,inv_inv,act_mul,he,map_smul,hF _ (norm_nonneg _)]
  simp only [ht,mul_left_comm ‖y‖]

theorem avg_smooth (hF : Hom F) (hf : Continuous F) (hx : x ≠ 0) (n : ℕ) :
    ContDiffAt ℝ ∞ (avg b n F) x := by
  let u := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := norm_smul_inv_norm (𝕜:=ℝ) hx
  have hp : x - -(‖x‖ • u) ≠ 0 := by
    rw [show ‖x‖ • u = x from smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) x,sub_neg_eq_add,
      ← two_smul ℝ]
    exact smul_ne_zero two_ne_zero hx
  have hc : Continuous fun g : GroupOf X => F (act g⁻¹ u) :=
    hf.comp ((act_cont.comp continuous_inv).clm_apply continuous_const)
  have hh := smooth_moment b (fun y i => turn u y (b i)) (fun i => turn_smooth hx hp (b i)) n hc
  have hg : Continuous (fun y : X => y - -(‖y‖ • u)) := by fun_prop
  apply (contDiffAt_const.mul ((contDiffAt_id.norm ℝ hx).mul hh)).congr_of_eventuallyEq
  filter_upwards [hg.continuousAt.eventually_ne hp] with y hy using shifted_avg b hF hu hy n

end Rotations

end Sections
end Paper
end
