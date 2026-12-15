module

public import Paper.InwardCuts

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

/-! ## Projection and mutual summands, including the interval case -/

open Test ConvexVol.Pencil
variable [Nontrivial X]

theorem Pair.projection (h : Pair s K L) (b : TheoremB) :
    ∃ p q : ℝ, 0 < p ∧ 0 < q ∧ ProjectionInequality p q 0 0 K L ∅ := by
  obtain ⟨_,u,_,hu,h₁⟩ := density_bounds h.left
  obtain ⟨_,v,_,hv,h₂⟩ := density_bounds h.right
  obtain ⟨w,_,hw,_,h₃⟩ := density_bounds h.sum
  have hs := zero_lt_one.trans h.exponent.1
  refine ⟨s*w/u,s*w/v,by positivity,by positivity,?_⟩
  intro F G H hf hg hh hc
  simp only [zero_add,pow_one,zero_mul,add_zero,one_div,inv_div]
  have he := ((mul_le_mul_of_nonneg_left (h₃ H hh).1 hs.le).trans (h.inward b hf hg hc)).trans
    (add_le_add (h₁ F hf).2 (h₂ G hg).2)
  rw [← mul_assoc,mul_comm (s*w)] at he
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div]
  exact (le_div_iff₀ (mul_pos hs hw)).mpr he

section intervals
omit [MeasurableSpace X] [BorelSpace X]

omit [Nontrivial X] [FiniteDimensional ℝ X] in
theorem interval_subadd (hn : d = 1) (hf : Hom f) (hp : ∀ x, 0 ≤ f x) : subadd f := by
  intro x y
  by_cases hx : x = 0
  · rw [hx,zero_add]
    exact le_add_of_nonneg_left (hp _)
  obtain ⟨c,rfl⟩ := (finrank_eq_one_iff_of_nonzero' x hx).mp hn y
  rw [show x+c • x = (1+c) • x by rw [add_smul,one_smul]]
  rcases le_total 0 c with hc|hc
  · rw [hf c hc,hf _ (add_nonneg zero_le_one hc),add_mul,one_mul]
  rcases le_total 0 (1+c) with h|h
  · rw [hf _ h,add_mul,one_mul]
    exact add_le_add le_rfl ((mul_nonpos_of_nonpos_of_nonneg hc (hp x)).trans (hp _))
  have neg (r : ℝ) (hr : r ≤ 0) : f (r • x) = -r*f (-x) := by
    rw [← hf _ (neg_nonneg.mpr hr),neg_smul,smul_neg,neg_neg]
  rw [neg c hc,neg _ h]
  exact le_add_of_nonneg_of_le (hp _) (mul_le_mul_of_nonneg_right (by linarith) (hp _))

theorem interval_summand (hn : d = 1) (hk : Window K) (hl : Window L) :
    ∃ p : ℝ, 0 < p ∧ Summand K (p • L) := by
  obtain ⟨v,hv⟩ := exists_ne (0:X)
  let p := min (ht K v / ht L v) (ht K (-v) / ht L (-v))
  have hnv := neg_ne_zero.mpr hv
  have hp : 0 < p := lt_min (div_pos (ht_pos hk hv) (ht_pos hl hv))
    (div_pos (ht_pos hk hnv) (ht_pos hl hnv))
  have hf := Plane.diff_hom hk.toSolid hl.toSolid p
  have h₁ : 0 ≤ Plane.diff K L p v :=
    sub_nonneg.mpr ((le_div_iff₀ (ht_pos hl hv)).mp (min_le_left _ _))
  have h₂ : 0 ≤ Plane.diff K L p (-v) :=
    sub_nonneg.mpr ((le_div_iff₀ (ht_pos hl hnv)).mp (min_le_right _ _))
  refine ⟨p,hp,summand_of_subadd hk hl hp.le (interval_subadd hn hf ?_)⟩
  intro x
  obtain ⟨c,rfl⟩ := (finrank_eq_one_iff_of_nonzero' v hv).mp hn x
  rcases le_total 0 c with hc|hc
  · rw [hf _ hc]
    exact mul_nonneg hc h₁
  rw [show c • v = -c • -v by rw [neg_smul,smul_neg,neg_neg],hf _ (neg_nonneg.mpr hc)]
  exact mul_nonneg (neg_nonneg.mpr hc) h₂

end intervals

theorem Pair.summands (h : Pair s K L) (b : TheoremB) :
    (∃ p : ℝ, 0 < p ∧ Summand K (p • L)) ∧ (∃ q : ℝ, 0 < q ∧ Summand L (q • K)) := by
  rcases eq_or_lt_of_le (show 1 ≤ d from Module.finrank_pos) with h₁|h₂
  · exact ⟨interval_summand h₁.symm h.left h.right,interval_summand h₁.symm h.right h.left⟩
  obtain ⟨p,q,hp,hq,h₀⟩ := h.projection b
  obtain ⟨_,_,hl,hr⟩ := h₀.summands h₂ h.left h.right hp hq le_rfl isOpen_empty
  exact ⟨⟨p,hp,hl⟩,⟨q,hq,hr⟩⟩

end Equality

end Paper
end
