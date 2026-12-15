module

public import Paper.NextCoordinate

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Triangle
open Cells
open Real Scalar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S F G : Set (E × ℝ)} {f g h : E × ℝ → ℝ} {x y : E} {u v t r a b c : ℝ} {k : ℕ}

variable (Y : Plan (base S) (base F) (marginal S f) (marginal F g) k)
    (Z : Plan (base S) (base G) (marginal S f) (marginal G h) k)
    (hs : Patch S f) (hf : Patch F g) (hg : Patch G h)

/-! ## One-dimensional substitution for a nonnegative linear combination -/

def combineLast (a b c : ℝ) (x : E) (t : ℝ) :=
  a*t + b*last Y (x,t) + c*last Z (x,t)

def combineRate (a b c : ℝ) (x : E) (t : ℝ) :=
  a + b*rate Y (x,t) + c*rate Z (x,t)

include hs hf hg

theorem last_deriv (a b c : ℝ) (ht : t ∈ vertical S x) :
    HasDerivAt (combineLast Y Z a b c x) (combineRate Y Z a b c x t) t := by
  simpa only [mul_one,combineLast,combineRate] using!
    (((hasDerivAt_id' t).const_mul a).add ((rate_deriv Y hs hf ht).const_mul b)).add
      ((rate_deriv Z hs hg ht).const_mul c)

theorem combine_pos (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hp : 0 < a+b+c)
    (ht : t ∈ vertical S x) : 0 < combineRate Y Z a b c x t := by
  have h₁ := rate_pos Y hs hf (p:=(x,t)) ht
  have h₂ := rate_pos Z hs hg (p:=(x,t)) ht
  unfold combineRate
  rcases ha.eq_or_lt with rfl|ha'
  · rcases hb.eq_or_lt with rfl|hb'
    · simp only [zero_add] at hp
      positivity
    · positivity
  · positivity

theorem last_change (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hp : 0 < a+b+c)
    (x : E) (H : ℝ → ℝ≥0∞) :
    (∫⁻ t in vertical S x,
      ENNReal.ofReal (combineRate Y Z a b c x t) * H (combineLast Y Z a b c x t)) ≤ ∫⁻ t, H t := by
  have hd (t) (ht : t ∈ vertical S x) := last_deriv Y Z hs hf hg a b c ht
  have hm : StrictMonoOn (combineLast Y Z a b c x) (vertical S x) := by
    apply strictMonoOn_of_deriv_pos (vertical_convex hs x)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    intro t ht
    rw [(hd t (interior_subset ht)).deriv]
    exact combine_pos Y Z hs hf hg ha hb hc hp (interior_subset ht)
  rw [← lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
    (vertical_open hs x).measurableSet (fun t ht => (hd t ht).hasDerivWithinAt) hm.monotoneOn]
  exact setLIntegral_le_lintegral _ _

theorem mix_join (a b c : ℝ) (x : E) (t : ℝ) :
    mix (join Y hs hf) (join Z hs hg) a b c (x,t) =
      (mix Y Z a b c x,combineLast Y Z a b c x t) := rfl

theorem jac_join (a b c : ℝ) (x : E) (t : ℝ) :
    jac (join Y hs hf) (join Z hs hg) a b c (x,t) =
      jac Y Z a b c x * combineRate Y Z a b c x t := by
  simp only [jac,join,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,combineRate]
  rw [mul_comm]

end Triangle
end Paper
end
