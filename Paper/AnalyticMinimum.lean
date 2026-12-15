module

public import Paper.AnalyticImplicit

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

namespace Moments
open ConvexVol.Volumes

/-! ## The stationary point is analytic, by positivity of the Hessian -/

open Laplace
variable {t : ℝ} {A : ℝ → Set X}

def recover : ((ℝ × X) →L[ℝ] ℝ) →L[ℝ] X :=
  (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.inr ℝ ℝ X))

theorem recover_gradient (μ : Measure X) [μ.IsAddHaarMeasure]
    (hk : Window (A t)) (a : X)
    (h : DifferentiableAt ℝ (fun p : ℝ × X => Tilt.mass μ (A p.1) p.2) (t,a)) :
    recover (fderiv ℝ (fun p : ℝ × X => Tilt.mass μ (A p.1) p.2) (t,a)) =
      grad μ (A t) a := by
  have he := (h.hasFDerivAt.comp a (hasFDerivAt_prodMk_right t a)).unique
    (gradient μ hk.compact a)
  apply ext_inner_right ℝ
  intro x
  rw [show recover _ = (InnerProductSpace.toDual ℝ X).symm
    ((fderiv ℝ (fun p : ℝ × X => Tilt.mass μ (A p.1) p.2) (t,a)).comp
      (ContinuousLinearMap.inr ℝ ℝ X)) from rfl,InnerProductSpace.toDual_symm_apply,he]
  rfl

theorem joint_gradient (μ : Measure X) [μ.IsAddHaarMeasure]
    (hk : ∀ᶠ s in 𝓝 t, Window (A s)) (a : X)
    (h : AnalyticAt ℝ (fun p : ℝ × X => Tilt.mass μ (A p.1) p.2) (t,a)) :
    AnalyticAt ℝ (fun p : ℝ × X => grad μ (A p.1) p.2) (t,a) := by
  refine ((recover.analyticAt _).comp h.fderiv).congr ?_
  filter_upwards [h.eventually_analyticAt,continuous_fst.continuousAt.eventually hk] with p hp hp'
  exact recover_gradient μ hp' p.2 hp.differentiableAt

variable [Nontrivial X]

theorem hess_injective (μ : Measure X) [μ.IsAddHaarMeasure] (hk : Window K) (a : X) :
    Function.Injective (hess μ K a) := by
  obtain ⟨c,hc,h⟩ := uniform_strong μ hk
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hv'
  have hp := (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hv'))).trans_le
    (h K hk.compact Subset.rfl a v)
  rw [hv,inner_zero_right] at hp
  exact (lt_irrefl _ hp)

theorem minimum_analytic (μ : Measure X) [μ.IsAddHaarMeasure]
    (hk : ∀ᶠ s in 𝓝 t, Window (A s))
    (h : ∀ a : X, AnalyticAt ℝ (fun p : ℝ × X => Tilt.mass μ (A p.1) p.2) (t,a)) :
    AnalyticAt ℝ (fun s => psi μ (A s)) t := by
  have hd := hk.self_of_nhds
  let a := tilt μ (A t)
  have hz : grad μ (A t) a = 0 := grad_zero (best_tilt μ hd)
  have hi : Function.Injective (fderiv ℝ (grad μ (A t)) a) := by
    rw [(hessian μ hd.compact a).fderiv]
    exact hess_injective μ hd a
  obtain ⟨b,hb,he,hg⟩ := implicit_function (joint_gradient μ hk a (h a)) hz hi
  have hs : AnalyticAt ℝ (fun s => (s,b s)) t := analyticAt_id.prod hb
  refine ((h a).comp_of_eq hs (Prod.ext rfl he)).congr ?_
  filter_upwards [hg,hk] with s h₀ hs'
  refine (best_of_zero (μ:=μ) (a:=b s) hs' ?_).best
  intro v
  rw [← pairing μ hs'.compact,h₀,inner_zero_right]

end Moments

end Paper
end
