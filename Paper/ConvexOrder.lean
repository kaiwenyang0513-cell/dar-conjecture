module

public import Paper.ThinVariation
public import Paper.PowerEquality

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

namespace Equality
open Scalar Real
variable {s r t : ℝ} {f g : X → ℝ} {P Q : Set X}

open SectionSpace WithLp
variable {N : ℕ} [NeZero N]

/-! ## Lemma 9.1. Removing the factor 2-s by taking N-th roots -/

def mgf (D : Set X) (f : X → ℝ) (t : ℝ) := avg D (fun x => exp (t*f x))

def amplified (N : ℕ) [NeZero N] (f : X → ℝ) (t : ℝ) (x : Slots X N) :=
  exp (t*∑ i, f (x i))

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] [InnerProductSpace ℝ X] in
theorem amplified_cont (N : ℕ) [NeZero N] (hf : Continuous f) (t : ℝ) :
    Continuous (amplified N f t) :=
  (continuous_const.mul (continuous_finsetSum _ fun i _ =>
    hf.comp (PiLp.continuous_apply 2 (fun _ => X) i))).rexp

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem amplified_convex (N : ℕ) [NeZero N] (hf : ConvexOn ℝ univ f) (ht : 0 < t) :
    ConvexOn ℝ univ (amplified N f t) := by
  refine ⟨convex_univ,fun x _ y _ a b ha hb he => ?_⟩
  refine le_trans (exp_le_exp.mpr ?_) (convexOn_exp.2 (mem_univ (t*∑ i, f (x i)))
    (mem_univ (t*∑ i, f (y i))) ha hb he)
  simp only [smul_eq_mul,mul_left_comm a t,mul_left_comm b t,← mul_add]
  apply mul_le_mul_of_nonneg_left _ ht.le
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => hf.2 (mem_univ (x i)) (mem_univ (y i)) ha hb he

theorem factor_mgf (N : ℕ) [NeZero N] (hd : Window D) (f : X → ℝ) (t : ℝ) :
    avg (power N D) (amplified N f t) = mgf D f t ^ N := by
  rw [avg,power_psi N hd,power_tilt N hd,mgf,avg,div_pow]
  congr 1
  let F (x : X) := weight (tilt volume D) x * exp (t*f x)
  have he (x : Slots X N) : weight (SectionSpace.diagonal N (tilt volume D)) x *
      amplified N f t x = ∏ i, F (x i) := by
    simp only [weight,amplified,F,PiLp.inner_apply,SectionSpace.diagonal,
      Finset.mul_sum,exp_sum,Finset.prod_mul_distrib]
  simp only [wtIntegral,he]
  rw [factor_integral hd.compact (fun _ => F),Finset.prod_const,Finset.card_univ,ZMod.card]

theorem Pair.exp_order (h : Pair s K L) (b : TheoremB) (hc : Continuous f)
    (hv : ConvexOn ℝ univ f) (ht : 0 < t) : mgf (K ∩ L) f t ≤ mgf K f t := by
  have hi : 0 ≤ mgf (K ∩ L) f t := avg_nonneg h.inter (fun _ _ => (exp_pos _).le)
  have hk : 0 ≤ mgf K f t := avg_nonneg h.left (fun _ _ => (exp_pos _).le)
  have hp := sub_pos.mpr h.exponent.2
  have hh := (constant_root hp).mul_const (mgf (K ∩ L) f t)
  rw [one_mul] at hh
  apply le_of_tendsto hh
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  let : NeZero n := ⟨hn.ne'⟩
  have hm := (h.copies n).weak_order b (amplified_cont n hc t)
    ((amplified_convex n hv ht).subset (subset_univ _) (power_window n h.left).convex)
    (fun _ _ => (exp_pos _).le)
  rw [copies_inter,factor_mgf n h.inter,factor_mgf n h.left] at hm
  have hh' := root_mono n (mul_nonneg hp.le (pow_nonneg hi n)) hm
  rwa [root_mul _ hp.le (pow_nonneg hi n),pow_root hn.ne' hi,pow_root hn.ne' hk] at hh'

theorem mgf_zero (hd : Window D) (f : X → ℝ) : mgf D f 0 = 1 := by
  simp only [mgf,zero_mul,exp_zero,avg_one hd]

theorem mgf_deriv (hd : Window D) (hc : Continuous f) : HasDerivAt (mgf D f) (avg D f) 0 := by
  have h := (exp_deriv volume hd.compact (tilt volume D) hc).div_const (psi volume D)
  simp only [exp_add] at h
  exact h

theorem Pair.order_left (h : Pair s K L) (b : TheoremB) (hc : Continuous f)
    (hv : ConvexOn ℝ univ f) : avg (K ∩ L) f ≤ avg K f := by
  apply sub_nonneg.mp
  apply right_min_deriv ((mgf_deriv h.left hc).sub (mgf_deriv h.inter hc)).hasDerivWithinAt
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Pi.sub_apply,Pi.sub_apply,mgf_zero h.left,mgf_zero h.inter,sub_self]
  exact sub_nonneg.mpr (h.exp_order b hc hv ht)

theorem lemma_9_1 (b : TheoremB) (h : Pair s K L) (hc : Continuous f)
    (hv : ConvexOn ℝ univ f) : avg (K ∩ L) f ≤ min (avg K f) (avg L f) := by
  refine le_min (h.order_left b hc hv) ?_
  rw [inter_comm]
  exact h.symm.order_left b hc hv

end Equality

end Paper
end
