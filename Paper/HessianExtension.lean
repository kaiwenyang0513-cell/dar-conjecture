module

public import Paper.SectionTests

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

namespace Family
variable (P : Family E I J)

namespace Tests
variable {P} {U : Set E} (h : P.Tests S U)
include h

/-! ## Extending identities at points of twice differentiability -/

theorem identity
    (hs : ∀ x ∈ U, ∃ A : Matrix I I ℝ, P.mat 1 x = P.mass x • lift 1 A ∧
      P.mat p x = P.mass x • lift p A)
    (hx : X ∈ S) :
    P.mat p X = P.mass X • lift p (P.hessian X) := by
  obtain ⟨x,hu,ht⟩ := mem_closure_iff_seq_limit.mp (h.dense hx)
  have hc : Continuous (lift p : Matrix I I ℝ → _) := continuous_matrix fun i j =>
    (continuous_id'.matrix_submatrix (pick i) (pick j)).matrix_det
  have hl := (hc.tendsto _).comp ((P.continuous_hessian (h.positive hx)).tendsto.comp ht)
  have hm := ((P.mass_smooth (n:=1)).continuous.tendsto _).comp ht
  apply tendsto_nhds_unique ((P.mat_continuous p).tendsto _ |>.comp ht)
  refine (hm.smul hl).congr' (Eventually.of_forall fun n => ?_)
  obtain ⟨A,h₁,h₂⟩ := hs (x n) (hu n)
  simp only [Function.comp_apply, P.recover (h.positive (h.samples (hu n))) h₁,h₂]

end Tests

end Family

end Sections
end Paper
end
