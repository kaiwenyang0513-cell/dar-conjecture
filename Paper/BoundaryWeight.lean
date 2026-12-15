module

public import Paper.HarmonicMinimum
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Barrier
open Bochner Real
open scoped ContDiff
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X}
    {h : X → ℝ} {x v : X} {s t ε : ℝ}

/-! ## Smooth regularization of an upper level set

The factor on forms is the square root of the scalar density.
Its square vanishes to every order at the edge. -/

def root (ε s : ℝ) := expNegInvGlue (s / ε)
def density (ε s : ℝ) := (root ε s)^2
def slope (ε s : ℝ) := 2*ε/s^2
def bend (ε s : ℝ) := -4*ε/s^3

theorem formula (he : 0 < ε) (hs : 0 < s) :
    root ε s = exp (-ε/s) := by
  rw [root,expNegInvGlue,ite_eq_right (not_le.mpr (div_pos hs he)),inv_div,neg_div]

theorem vanishes (he : 0 < ε) (hs : s ≤ 0) : root ε s = 0 :=
  expNegInvGlue.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs he.le)

theorem mono (he : 0 < ε) : Monotone (root ε) :=
  fun _ _ h => expNegInvGlue.monotone (div_le_div_of_nonneg_right h he.le)

theorem positive (he : 0 < ε) (hs : 0 < s) : 0 < root ε s :=
  expNegInvGlue.pos_of_pos (div_pos hs he)

theorem bounded (ε s : ℝ) : root ε s ∈ Icc (0:ℝ) 1 := by
  refine ⟨expNegInvGlue.nonneg _,?_⟩
  rw [root,expNegInvGlue]
  split
  · exact zero_le_one
  next h => exact exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr (le_of_not_ge h)))

theorem slope_pos (he : 0 < ε) (hs : 0 < s) : 0 < slope ε s :=
  div_pos (mul_pos two_pos he) (sq_pos_of_pos hs)

theorem concave_log (he : 0 < ε) (hs : 0 < s) : bend ε s ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)

theorem smooth (ε : ℝ) : ContDiff ℝ ∞ (root ε) :=
  expNegInvGlue.contDiff.comp (contDiff_id.div_const ε)

theorem density_derivative (he : 0 < ε) (hs : 0 < s) :
    HasDerivAt (density ε) (density ε s * slope ε s) s := by
  have hd := (((hasDerivAt_const s (-ε)).div (hasDerivAt_id' s) hs.ne').exp).pow 2
  refine HasDerivAt.congr_of_eventuallyEq (f:=fun t => exp (-ε/t)^2) ?_ ?_
  · rw [density,slope,formula he hs]
    convert hd using 1
    simp only [Pi.div_apply]
    ring
  filter_upwards [lt_mem_nhds hs] with t ht
  exact congrArg (·^2) (formula he ht)

theorem slope_derivative (hs : 0 < s) : HasDerivAt (slope ε) (bend ε s) s := by
  have hd := (hasDerivAt_const s (2*ε)).div ((hasDerivAt_id' s).pow 2) (sq_pos_of_pos hs).ne'
  change HasDerivAt ((fun _ : ℝ => 2*ε) / ((fun x : ℝ => x)^2)) (bend ε s) s
  convert hd using 1
  simp only [bend,Pi.pow_apply]
  field_simp
  ring

structure Defining (U : Set X) (h : X → ℝ) : Prop where
  opened : IsOpen U
  compact : IsCompact (closure U)
  regular : ∀ x ∈ closure U, ContDiffAt ℝ ∞ h x
  pos : ∀ x ∈ U, 0 < h x
  edge : ∀ x ∈ closure U, 0 < h x → x ∈ U

end Barrier
end Paper
end
