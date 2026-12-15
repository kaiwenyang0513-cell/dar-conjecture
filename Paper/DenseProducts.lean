module

public import Paper.SectionRays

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

/-! ## Extending the countable set of exterior-product tests -/

omit [Fintype I] in
theorem lift_cont (p : ℕ) : Continuous (lift p : Matrix I (Fin p) ℝ → _) := by
  exact continuous_matrix fun s t =>
    (continuous_id'.matrix_submatrix (pick s) (pick t)).matrix_det

omit [Fintype I] in
theorem minors_cont (p : ℕ) :
    Continuous (fun F : Matrix I (Fin p) ℝ => (lift p F).col (full p)) :=
  continuous_pi fun s => (lift_cont p).matrix_elem s _

def rootTest (F : Matrix I (Fin p) ℝ) (x : E) :=
  P.scalar ((lift p F).col (full p)) x ^ ((Fintype.card I-p : ℕ) : ℝ)⁻¹

theorem root_cont (p : ℕ) :
    Continuous (fun z : Matrix I (Fin p) ℝ × E => P.rootTest z.1 z.2) := by
  have hc := (minors_cont (I:=I) p).comp (continuous_fst (Y:=E))
  have hm := (P.mat_continuous p).comp (continuous_snd (X:=Matrix I (Fin p) ℝ))
  exact (hc.dotProduct (hm.matrix_mulVec hc)).rpow_const (fun _ => Or.inr (by positivity))

variable {P}

theorem extend_root {U : Set E} {T : Set (Matrix I (Fin p) ℝ)} (ht : Dense T)
    (hu : S ⊆ closure U)
    (h : ∀ F ∈ T, ∀ x ∈ U, ∀ y ∈ U, P.rootTest F x + P.rootTest F y ≤ P.rootTest F (x+y))
    {ω : Idx I p → ℝ} (hw : Simple ω) :
    StrongRoot S (Fintype.card I-p) (P.scalar ω) := by
  rintro x hx y hy
  obtain ⟨F,rfl⟩ := hw
  let : FrechetUrysohnSpace (Matrix I (Fin p) ℝ) :=
    inferInstanceAs (FrechetUrysohnSpace (I → Fin p → ℝ))
  obtain ⟨f,hf,hf'⟩ := mem_closure_iff_seq_limit.mp (ht F)
  obtain ⟨u,hm,hu'⟩ := mem_closure_iff_seq_limit.mp (hu hx)
  obtain ⟨v,hv,hv'⟩ := mem_closure_iff_seq_limit.mp (hu hy)
  have h₁ := ((P.root_cont p).tendsto (F,x)).comp (hf'.prodMk_nhds hu')
  have h₂ := ((P.root_cont p).tendsto (F,y)).comp (hf'.prodMk_nhds hv')
  have h₃ := ((P.root_cont p).tendsto (F,x+y)).comp (hf'.prodMk_nhds (hu'.add hv'))
  exact le_of_tendsto_of_tendsto (h₁.add h₂) h₃
    (Eventually.of_forall fun n => h _ (hf n) _ (hm n) _ (hv n))

end Family

end Sections
end Paper
end
