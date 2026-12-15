module

public import Paper.Stationary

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

/-! ## Fréchet derivatives of the Laplace integral -/

namespace Laplace
open Metric
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} {a : X}

def kernel (f : X → Y) (a x : X) : X →L[ℝ] Y :=
  ContinuousLinearMap.smulRightL ℝ X Y (weight a x • innerSL ℝ x) (f x)

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem kernel_apply (f : X → Y) (a x v : X) :
    kernel f a x v = (weight a x * ⟪x,v⟫) • f x := rfl

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem kernel_cont (hf : Continuous f) :
    Continuous (fun z : X × X => kernel f z.1 z.2) := by
  unfold kernel weight
  fun_prop

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem kernel_at (hf : Continuous f) (a : X) : Continuous (kernel f a) :=
  (kernel_cont hf).comp (continuous_const.prodMk continuous_id)

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem der_kernel (f : X → Y) (a x : X) :
    HasFDerivAt (fun b => weight b x • f x) (kernel f a x) a := by
  have he : (fun b => ⟪b,x⟫) = innerSL ℝ x := funext fun b => real_inner_comm _ _
  have h : HasFDerivAt (fun b => ⟪b,x⟫) (innerSL ℝ x) a := by
    rw [he]
    exact (innerSL ℝ x).hasFDerivAt
  exact h.exp.smul_const (f x)

theorem transform (μ : Measure X) [μ.IsAddHaarMeasure] (hd : IsCompact D)
    (hf : Continuous f) (a : X) :
    HasFDerivAt (fun b => ∫ x in D, weight b x • f x ∂μ)
      (∫ x in D, kernel f a x ∂μ) a := by
  obtain ⟨M,hM⟩ := ((isCompact_closedBall a 1).prod hd).exists_bound_of_continuousOn
    (kernel_cont hf).continuousOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F':=kernel f)
    (F:=fun b x => weight b x • f x) (bound:=fun _ => M) (closedBall_mem_nhds _ zero_lt_one)
    (Eventually.of_forall (fun b => ((weight_cont b).smul hf).aestronglyMeasurable))
    (((weight_cont a).smul hf).continuousOn.integrableOn_compact hd)
    (kernel_at hf a).aestronglyMeasurable ?_
    (continuous_const.continuousOn.integrableOn_compact hd)
    (Eventually.of_forall (fun x b _ => der_kernel f b x))
  filter_upwards [ae_restrict_mem hd.measurableSet] with x hx
  exact fun b hb => hM (b,x) ⟨hb,hx⟩

def grad (μ : Measure X) (D : Set X) (a : X) := ∫ x in D, weight a x • x ∂μ
def hess (μ : Measure X) (D : Set X) (a : X) := ∫ x in D, kernel id a x ∂μ

theorem pairing (μ : Measure X) [μ.IsAddHaarMeasure] (hd : IsCompact D) (a v : X) :
    ⟪v,grad μ D a⟫ = wtIntegral μ D a (fun x => ⟪v,x⟫) := by
  have h : IntegrableOn (fun x => weight a x • x) D μ :=
    ((weight_cont a).smul continuous_id).continuousOn.integrableOn_compact hd
  rw [grad,← integral_inner h]
  simp only [real_inner_smul_right,wtIntegral]

theorem grad_zero (h : Best μ D a) : grad μ D a = 0 := by
  apply ext_inner_left ℝ
  intro v
  rw [pairing μ h.body.compact,h.zero,inner_zero_right]

theorem gradient (μ : Measure X) [μ.IsAddHaarMeasure] (hd : IsCompact D) (a : X) :
    HasFDerivAt (Tilt.mass μ D) (innerSL ℝ (grad μ D a)) a := by
  have hi := transform μ hd (f:=fun _ => (1:ℝ)) continuous_const a
  have he : (∫ x in D, kernel (fun _ => (1:ℝ)) a x ∂μ) = innerSL ℝ (grad μ D a) := by
    ext v
    rw [ContinuousLinearMap.integral_apply
      ((kernel_at continuous_const a).continuousOn.integrableOn_compact hd),
      innerSL_apply_apply,real_inner_comm,pairing μ hd]
    simp only [kernel_apply,smul_eq_mul,mul_one,wtIntegral,real_inner_comm v]
  rw [he] at hi
  simp only [smul_eq_mul,mul_one,weight] at hi
  exact hi

theorem hessian (μ : Measure X) [μ.IsAddHaarMeasure] (hd : IsCompact D) (a : X) :
    HasFDerivAt (grad μ D) (hess μ D a) a := transform μ hd continuous_id a

theorem hess_pair (μ : Measure X) [μ.IsAddHaarMeasure] (hd : IsCompact D) (a v w : X) :
    ⟪v,hess μ D a w⟫ = ∫ x in D, weight a x * ⟪v,x⟫ * ⟪w,x⟫ ∂μ := by
  have hi : IntegrableOn (kernel id a) D μ :=
    (kernel_at continuous_id a).continuousOn.integrableOn_compact hd
  have hc : Continuous (fun x => kernel id a x w) := by
    exact (kernel_at continuous_id a).clm_apply continuous_const
  rw [hess,ContinuousLinearMap.integral_apply hi,← integral_inner
    (hc.continuousOn.integrableOn_compact hd)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [kernel_apply,id_eq,real_inner_smul_right,real_inner_comm w]
  ring

theorem hess_quad (μ : Measure X) [μ.IsAddHaarMeasure] (hd : IsCompact D) (a v : X) :
    ⟪v,hess μ D a v⟫ = ∫ x in D, weight a x * ⟪v,x⟫^2 ∂μ := by
  rw [hess_pair μ hd]
  simp only [sq,mul_assoc]

end Laplace

end Paper
end
