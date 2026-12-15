module

public import Paper.SquareMetric

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Bochner
open Compound
variable {I J : Type*} [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]
    {p : ℕ} {i j k : I} {A B C R : Matrix I I ℝ}

namespace Minimum
open MeasureTheory Quadratic
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {M : X → Op I}
    {a b : X → Total I} {z : ℕ → X → Total I} {S : Set (X → Total I)}

/-! ## The minimizing harmonic representative in the completion -/

def least (μ : Measure X) (M : X → Op I) (S : Set (X → Total I)) :=
  sInf (value μ M '' S)

structure Trials (μ : Measure X) (S : Set (X → Total I)) : Prop where
  ne : S.Nonempty
  finite : ∀ a ∈ S, MemLp a 2 μ
  middle : ∀ a ∈ S, ∀ b ∈ S, (1/2:ℝ) • (a+b) ∈ S

structure Minimizes (μ : Measure X) (M : X → Op I) (S : Set (X → Total I))
    (a : X → Total I) : Prop where
  finite : MemLp a 2 μ
  limit : ∃ z : ℕ → X → Total I, (∀ n, z n ∈ S) ∧ Small μ (fun n => a-z n)
  value_eq : value μ M a = least μ M S

theorem bounded (h : Uniform μ M) (g : Trials μ S) : BddBelow (value μ M '' S) := by
  refine ⟨0,?_⟩
  rintro _ ⟨a,ha,rfl⟩
  exact h.nonnegative (g.finite _ ha)

theorem least_le (h : Uniform μ M) (g : Trials μ S) (ha : a ∈ S) :
    least μ M S ≤ value μ M a :=
  csInf_le (bounded h g) (mem_image_of_mem _ ha)

theorem minimizing_seq (h : Uniform μ M) (g : Trials μ S) :
    ∃ z : ℕ → X → Total I, (∀ n, z n ∈ S) ∧
      Tendsto (fun n => value μ M (z n)) atTop (𝓝 (least μ M S)) := by
  obtain ⟨u,_,hu,hi⟩ := exists_seq_tendsto_sInf (g.ne.image _) (bounded h g)
  choose z hz he using hi
  exact ⟨z,hz,by simp_rw [he];exact hu⟩

theorem minimize (h : Uniform μ M) (g : Trials μ S) : ∃ a, Minimizes μ M S a := by
  obtain ⟨z,hz,ht⟩ := minimizing_seq h g
  have hf (n) := g.finite _ (hz n)
  obtain ⟨c,hc,hb⟩ := h.lower
  have hu : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, size μ (z m - z n) < ε := by
    intro ε he
    obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually
      (gt_mem_nhds (show least μ M S < least μ M S + c*ε/4 by
        exact lt_add_of_pos_right _ (by positivity))))
    refine ⟨N,fun m hm n hn => ?_⟩
    have h₁ := least_le h g (g.middle _ (hz m) _ (hz n))
    have h₂ := h.parallelogram (hf m) (hf n)
    have h₃ := hb _ ((hf m).sub (hf n))
    apply lt_of_mul_lt_mul_left _ hc.le
    linarith [hN m hm,hN n hn]
  obtain ⟨a,ha,h₀⟩ := complete hf hu
  exact ⟨a,ha,⟨z,hz,h₀⟩,tendsto_nhds_unique (h.value_limit ha h₀) ht⟩

theorem Minimizes.orthogonal (ha : Minimizes μ M S a) (h : Uniform μ M) (g : Trials μ S)
    (hb : MemLp b 2 μ) (hv : ∀ z ∈ S, ∀ t : ℝ, z+t • b ∈ S) :
    pair μ M b a = 0 := by
  obtain ⟨z,hz,ht⟩ := ha.limit
  have hh (t : ℝ) : 0 ≤ 2*t * pair μ M b a + t^2 * value μ M b := by
    have he : Small μ (fun n => a+t • b - (z n+t • b)) := by
      simpa only [add_sub_add_right_eq_sub] using ht
    have hm : least μ M S ≤ value μ M (a+t • b) :=
      ge_of_tendsto (h.value_limit (ha.finite.add (hb.const_smul _)) he)
        (Eventually.of_forall fun n => least_le h g (hv _ (hz n) t))
    rw [h.increment ha.finite hb,← ha.value_eq] at hm
    linarith
  have hp := h.nonnegative hb
  have hc : 0 < value μ M b + 1 := by linarith
  have hi := hh (-(pair μ M b a)/(value μ M b+1))
  field_simp at hi
  by_contra hn
  nlinarith [sq_pos_of_ne_zero hn,mul_nonneg (sq_nonneg (pair μ M b a)) hp]

end Minimum

end Bochner
end Paper
end
