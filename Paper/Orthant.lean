module

public import Paper.LinearJacobian
public import Paper.Minimum
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Pi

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

/-! ## Test of the minimum by independent support inequalities -/

namespace Coordinates
open Module Real
variable {ι : Type*} [Fintype ι]

omit [MeasurableSpace X] [BorelSpace X] in
theorem dual_coordinates (u : Basis ι ℝ X) :
    ∃ e : X ≃L[ℝ] (ι → ℝ), ∀ x i, e x i = ⟪u i,x⟫ := by
  let L : X →ₗ[ℝ] (ι → ℝ) := LinearMap.pi (fun i => (innerSL ℝ (u i)).toLinearMap)
  have hi : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hz : (innerSL ℝ x).toLinearMap = 0 := by
      apply u.ext
      intro i
      change ⟪x,u i⟫ = 0
      rw [real_inner_comm]
      exact congrFun hx i
    exact inner_self_eq_zero.mp (show ⟪x,x⟫ = 0 from LinearMap.congr_fun hz x)
  have hn : d = finrank ℝ (ι → ℝ) := (finrank_eq_card_basis u).trans (finrank_pi _).symm
  have hb : Function.Bijective L :=
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hn).mp hi⟩
  exact ⟨(LinearEquiv.ofBijective L hb).toContinuousLinearEquiv,fun _ _ => rfl⟩

def halfExp (a : ℝ) := (Iic a).indicator (fun y => exp (a⁻¹*y))

theorem half_integral {a : ℝ} (ha : 0 < a) :
    (∫ y, halfExp a y) = exp 1*a := by
  rw [halfExp,integral_indicator measurableSet_Iic,integral_exp_mul_Iic (inv_pos.mpr ha),
    inv_mul_cancel₀ ha.ne',div_inv_eq_mul]

theorem orthant (b : ι → ℝ) (hb : ∀ i, 0 < b i) (S : Set (ι → ℝ)) :
    (∫ y in S, ∏ i, halfExp (b i) (y i)) ≤ exp 1 ^ Fintype.card ι * ∏ i, b i := by
  have hi (i : ι) : Integrable (halfExp (b i)) :=
    (integrable_indicator_iff measurableSet_Iic).mpr
      (integrableOn_exp_mul_Iic (inv_pos.mpr (hb i)) _)
  have hi' : Integrable (fun y : ι → ℝ => ∏ i, halfExp (b i) (y i)) := by
    rw [volume_pi]
    exact Integrable.fintype_prod (μ:=fun _ => volume) (f:=fun i => halfExp (b i)) hi
  have hp (y : ι → ℝ) : 0 ≤ ∏ i, halfExp (b i) (y i) :=
    Finset.prod_nonneg fun _ _ => indicator_nonneg (fun _ _ => (exp_pos _).le) _
  refine (setIntegral_le_integral hi' (Eventually.of_forall hp)).trans_eq ?_
  rw [integral_fintype_prod_volume_eq_prod (E:=fun _ => ℝ) (fun i => halfExp (b i))]
  simp only [half_integral (hb _),Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]

theorem basis_test (μ : Measure X) [μ.IsAddHaarMeasure] (u : Basis ι ℝ X) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : Set X, Window D → ∀ b : ι → ℝ, (∀ i, 0 < b i) →
      (∀ i, ∀ x ∈ D, ⟪u i,x⟫ ≤ b i) → psi μ D ≤ C * ∏ i, b i := by
  obtain ⟨e,he⟩ := dual_coordinates u
  have hp := positive μ volume e
  refine ⟨_,mul_pos hp (pow_pos (exp_pos 1) (Fintype.card ι)),?_⟩
  intro D hd b hb h
  let a := ∑ i, (b i)⁻¹ • u i
  let F (y : ι → ℝ) := ∏ i, halfExp (b i) (y i)
  have hF : Tilt.mass μ D a = ∫ x in D, F (e x) ∂μ := by
    apply setIntegral_congr_fun hd.compact.measurableSet
    intro x hx
    simp only [a,sum_inner,real_inner_smul_left,exp_sum,F,he,halfExp,
      indicator_of_mem (show ⟪u _,x⟫ ∈ Iic (b _) from h _ x hx)]
  refine (le_tilt μ D a).trans ?_
  change Tilt.mass μ D a ≤ _
  rw [hF,integral_image μ volume e D F,mul_assoc]
  exact mul_le_mul_of_nonneg_left (orthant b hb _) hp.le

end Coordinates

end Paper
end
