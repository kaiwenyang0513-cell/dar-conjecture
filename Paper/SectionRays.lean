module

public import Paper.FirstDensity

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

/-! ## Restricting the signed family to pairs of positive directions -/

def pair (x y : E) (a : Fin 2 → ℝ) := a 0 • x + a 1 • y

def Ray (p : ℕ) (x y : E) :=
  HasPositive (Fintype.card I-p) (Ici 0) (fun a => P.mat p (pair x y a))

variable {P}

omit [LinearOrder I] in
theorem Ray.nonnegative (h : P.Ray p X Y) : (P.mat p X).PosSemidef := by
  obtain ⟨C,hC,he⟩ := h
  let a : Fin 2 → ℝ := ![1,0]
  have ha : 0 ≤ a := by intro i; fin_cases i <;> norm_num [a]
  have ha' : value C a = P.mat p X := by simpa [a,pair] using he (show a ∈ Ici 0 from ha)
  rw [← ha']
  exact value_pos hC ha

omit [LinearOrder I] in
theorem Ray.positive (h : P.Ray p X Y) (ω : Idx I p → ℝ) :
    PositiveRay (fun t => P.scalar ω (X+t • Y)) := by
  obtain ⟨C,hC,he⟩ := h
  let a : Fin 2 → ℝ := ![1,0]
  let b : Fin 2 → ℝ := ![0,1]
  have ha : 0 ≤ a := by intro i; fin_cases i <;> norm_num [a]
  have hb : 0 ≤ b := by intro i; fin_cases i <;> norm_num [b]
  obtain ⟨Q,hQ,hq⟩ := positive_test hC ω ha hb
  refine ⟨Q,hQ,fun t ht => ?_⟩
  have hh : a+t • b ∈ Ici (0 : Fin 2 → ℝ) :=
    add_nonneg ha (smul_nonneg ht hb)
  have he' : value C (a+t • b) = P.mat p (X+t • Y) := by simpa [a,b,pair] using he hh
  simp only [← hq t ht,he',scalar]

omit [LinearOrder I] in
theorem mat_continuous (P : Family E I J) (p : ℕ) : Continuous (P.mat p) :=
  continuous_pi fun i => continuous_pi fun j => (P.mat_smooth (n:=1) p i j).continuous

omit [LinearOrder I] in
theorem Ray.extend {U : Set E} (h : ∀ x ∈ U, ∀ y ∈ U, P.Ray p x y)
    (hx : X ∈ closure U) (hy : Y ∈ closure U) : P.Ray p X Y := by
  obtain ⟨x,hx,hx'⟩ := mem_closure_iff_seq_limit.mp hx
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff_seq_limit.mp hy
  refine HasPositive.limit (l:=atTop) (F:=fun n a => P.mat p (pair (x n) (y n) a))
    (fun a j => (a.property j).le) (fun n => h _ (hx n) _ (hy n)) (fun a _ => ?_)
  exact ((P.mat_continuous p).tendsto _).comp
    ((hx'.const_smul (a 0)).add (hy'.const_smul (a 1)))

end Family

end Sections
end Paper
end
