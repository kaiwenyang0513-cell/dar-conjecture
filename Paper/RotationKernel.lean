module

public import Paper.LocalRotations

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

/-! ## A polynomial approximate identity on the rotation group

Powers of one plus the dimension plus the trace concentrate at the
identity. Using a polynomial kernel keeps each regularization smooth
by a finite expansion in coordinates. -/

def weight (g : GroupOf X) : ℝ :=
  ((Fintype.card I : ℝ) + 1) + ∑ i, ⟪b i, act g (b i)⟫

theorem weight_cont : Continuous (weight b) :=
  continuous_const.add (continuous_finsetSum _ fun _ _ =>
    continuous_const.inner (act_cont.clm_apply continuous_const))

theorem weight_pos (g : GroupOf X) : 0 < weight b g := by
  have hh : (∑ _ : I, (-1:ℝ)) ≤ ∑ i, ⟪b i,act g (b i)⟫ := by
    apply Finset.sum_le_sum
    intro i _
    have hh := (abs_le.mp (abs_real_inner_le_norm (b i) (act g (b i)))).1
    simpa only [act_norm,b.norm_eq_one,mul_one] using hh
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_neg,mul_one] at hh
  unfold weight
  linarith only [hh]

theorem maximum (h : g ≠ 1) : weight b g < weight b 1 := by
  have hl (i : I) : ⟪b i,act g (b i)⟫ ≤ 1 := by
    simpa only [act_norm,b.norm_eq_one,mul_one] using real_inner_le_norm (b i) (act g (b i))
  simp only [weight,act_one,real_inner_self_eq_norm_sq,b.norm_eq_one,one_pow,add_lt_add_iff_left]
  refine lt_of_le_of_ne (Finset.sum_le_sum (fun i _ => hl i)) ?_
  intro he
  have hall := (Finset.sum_eq_sum_iff_of_le (fun i _ => hl i)).mp he
  apply h
  apply act_injective
  have he' : (act g).toLinearMap = (act 1 : X →L[ℝ] X).toLinearMap := by
    apply b.toBasis.ext
    intro i
    exact Padded.equals_unit (b.norm_eq_one i)
      (show ‖act g (b i)‖ ≤ 1 by rw [act_norm,b.norm_eq_one]) (hall i (Finset.mem_univ i)).ge
  exact ContinuousLinearMap.coe_injective he'

theorem integrable (hf : Continuous f) : Integrable f (law X) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def mass (n : ℕ) := ∫ g, weight b g ^ n ∂law X

theorem mass_pos (n : ℕ) : 0 < mass b n :=
  integral_pos_of_integrable_nonneg_nonzero ((weight_cont b).pow n)
    (integrable ((weight_cont b).pow n)) (fun g => pow_nonneg (weight_pos b g).le n)
    (pow_ne_zero n (weight_pos b 1).ne')

end Rotations

end Sections
end Paper
end
