module

public import Paper.HessianExtension
public import Mathlib.Analysis.Calculus.LHopital

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Sections

open Compound Homogeneous SectionData Real
open scoped MatrixOrder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    {X Y Z : E} {I J : Type*} [LinearOrder I] [Fintype I]
    [Fintype J] [DecidableEq J] {p q : ℕ}

/-! ## The second-order limit at a point of differentiability of the derivative -/

theorem slope_limit {f g : ℝ → ℝ} {u : ℝ}
    (hf : ∀ᶠ t in 𝓝 0, HasDerivAt f (g t) t) (hg : HasDerivAt g u 0) :
    Tendsto (fun t => (f t-f 0-t*g 0)/(t^2/2)) (𝓝[>] 0) (𝓝 u) := by
  have hd : ∀ᶠ t in 𝓝 0, HasDerivAt (fun x => f x-f 0-x*g 0) (g t-g 0) t := by
    filter_upwards [hf] with t ht
    simpa only [one_mul] using! (ht.sub_const (f 0)).sub ((hasDerivAt_id' t).mul_const (g 0))
  have hq (t : ℝ) : HasDerivAt (fun x => x^2/2) t t := by
    convert ((hasDerivAt_id' t).pow 2).div_const 2 using 1
    norm_num
  apply HasDerivAt.lhopital_zero_nhdsGT (f':=fun t => g t-g 0) (g':=fun t => t)
    (hd.filter_mono nhdsWithin_le_nhds) (Eventually.of_forall hq)
    (eventually_mem_nhdsWithin.mono (fun _ ht => ne_of_gt ht))
  · simpa using (hd.self_of_nhds.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0)))
  · simpa using ((hq 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
  · simpa only [zero_add,smul_eq_mul,div_eq_inv_mul] using hg.tendsto_slope_zero_right

def remainder (f : E → ℝ) (x e : E) (t : ℝ) :=
    (f (x+t • e)-f x-t*(fderiv ℝ f x e))/(t^2/2)

theorem second_limit {f : E → ℝ} {D : E →L[ℝ] E →L[ℝ] ℝ}
    (hf : ∀ᶠ y in 𝓝 X, DifferentiableAt ℝ f y)
    (hd : HasFDerivAt (fderiv ℝ f) D X) (e : E) :
    Tendsto (remainder f X e) (𝓝[>] 0) (𝓝 (D e e)) := by
  let c (t : ℝ) := X+t • e
  have hc (t : ℝ) : HasDerivAt c e t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const e).const_add X
  have hz : c 0 = X := by simp [c]
  have ha : ∀ᶠ t in 𝓝 0, HasDerivAt (f ∘ c) (fderiv ℝ f (c t) e) t := by
    have ht : Tendsto c (𝓝 0) (𝓝 X) := hz ▸ (hc 0).continuousAt.tendsto
    filter_upwards [ht.eventually hf] with t h
    exact h.hasFDerivAt.comp_hasDerivAt t (hc t)
  have hb : HasDerivAt (fun t => fderiv ℝ f (c t) e) (D e e) 0 := by
    simpa only [Function.comp_apply,map_zero,add_zero] using
      (hd.comp_hasDerivAt_of_eq 0 (hc 0) hz.symm).clm_apply (hasDerivAt_const (0:ℝ) e)
  simpa only [Function.comp_apply,hz] using! slope_limit ha hb

end Sections
end Paper
end
