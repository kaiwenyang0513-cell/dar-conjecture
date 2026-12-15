module

public import Paper.PointBalance
public import Paper.GrowthFactor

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

namespace Growth
open Scalar Real SectionData
variable {s a b c A B C J δ γ t τ f g h u v w D₀ ε : ℝ} {n k l m p : ℕ}

/-! ## Integrating the cancellation

Here the source has density T, with integral one. W is the rate
times T. The same two inequalities bound W on both sides by
integrable functions, also when a diagonal derivative is large. -/

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} {T F G W H : α → ℝ}

/-- The sum-cell integral is at most C and the marked integral is J. -/
theorem mean_error (hs : s ∈ Ioo (1:ℝ) 2) (hc : 0 < C) (hj : 0 < J)
    (it : Integrable T ν) (ht : ∫ x, T x ∂ν = 1)
    (iF : Integrable F ν) (hF : ∫ x, F x ∂ν ≤ C)
    (iG : Integrable G ν) (hG : ∫ x, G x ∂ν = J) :
    ∫ x, (s/(2-s)*(F x/C-T x) + (G x/J-T x)) ∂ν ≤ 0 := by
  have hf : Integrable (fun x => F x/C-T x) ν := (iF.div_const C).sub it
  have hg : Integrable (fun x => G x/J-T x) ν := (iG.div_const J).sub it
  rw [integral_add (hf.const_mul _) hg,
    integral_const_mul,integral_sub (iF.div_const C) it,integral_sub (iG.div_const J) it,
    integral_div,integral_div,hG,ht,div_self hj.ne',sub_self,add_zero]
  exact mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg (zero_lt_one.trans hs.1).le (sub_nonneg.mpr hs.2.le))
    (sub_nonpos.mpr ((div_le_one hc).mpr hF))

/-- The asserted mean derivative and its consequence at a positive time. -/
theorem mean_rate (hs : s ∈ Ioo (1:ℝ) 2) (hc : 0 < C) (hj : 0 < J)
    (it : Integrable T ν) (ht : ∫ x, T x ∂ν = 1)
    (iF : Integrable F ν) (hF : ∫ x, F x ∂ν ≤ C)
    (iG : Integrable G ν) (hG : ∫ x, G x ∂ν = J)
    (hw : AEStronglyMeasurable W ν)
    (he : ∀ᵐ x ∂ν, ((l:ℝ)+δ-ε)*T x ≤ W x + s/(2-s)*(F x/C-T x) + (G x/J-T x))
    (hb : 0 < b) (iH : Integrable H ν)
    (hm : ∀ᵐ x ∂ν, a*T x+b*W x ≤ H x) :
    Integrable W ν ∧ (l:ℝ)+δ-ε ≤ ∫ x, W x ∂ν ∧
      a+b*((l:ℝ)+δ-ε) ≤ ∫ x, H x ∂ν := by
  let R := fun x => s/(2-s)*(F x/C-T x) + (G x/J-T x)
  have iR : Integrable R ν := (((iF.div_const C).sub it).const_mul _).add ((iG.div_const J).sub it)
  have hR : ∫ x, R x ∂ν ≤ 0 := mean_error hs hc hj it ht iF hF iG hG
  have hlo : (fun x => ((l:ℝ)+δ-ε)*T x - R x) ≤ᵐ[ν] W := by
    filter_upwards [he] with x hx
    exact sub_le_iff_le_add.mpr (by rwa [add_assoc] at hx)
  have hhi : W ≤ᵐ[ν] (fun x => (H x-a*T x)/b) := by
    filter_upwards [hm] with x hx
    exact (le_div_iff₀' hb).mpr (le_sub_iff_add_le'.mpr hx)
  have iLo := (it.const_mul ((l:ℝ)+δ-ε)).sub iR
  have iw := integrable_of_le_of_le hw hlo hhi iLo ((iH.sub (it.const_mul a)).div_const b)
  have h₁ := integral_mono_ae iLo iw hlo
  simp only [Pi.sub_apply] at h₁
  rw [integral_sub (it.const_mul _) iR,integral_const_mul,ht,mul_one] at h₁
  have h₂ : (l:ℝ)+δ-ε ≤ ∫ x, W x ∂ν := by linarith only [h₁,hR]
  have h₃ := integral_mono_ae ((it.const_mul a).add (iw.const_mul b)) iH hm
  simp only [Pi.add_apply] at h₃
  rw [integral_add (it.const_mul _) (iw.const_mul _),integral_const_mul,integral_const_mul,
    ht,mul_one] at h₃
  exact ⟨iw,h₂,(add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂ hb.le)).trans h₃⟩

end Growth

end Paper
end
