module

public import Paper.CoefficientLimits

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Homogeneous

variable {J : Type*} [Fintype J] [DecidableEq J] {q : ℕ}
    {K : Type*}
open scoped MatrixOrder

/-! ## Homogeneous matrix densities with positive semidefinite coefficients -/

def HasPositive (q : ℕ) (S : Set (J → ℝ)) (F : (J → ℝ) → Matrix K K ℝ) : Prop :=
  ∃ C : Exponent J q → Matrix K K ℝ, (∀ r, (C r).PosSemidef) ∧ EqOn (value C) F S

theorem value_pos {C : Exponent J q → Matrix K K ℝ} (hC : ∀ r, (C r).PosSemidef)
    {a : J → ℝ} (ha : 0 ≤ a) : (value C a).PosSemidef :=
  posSemidef_sum _ fun r _ => (hC r).smul (term_nonneg r ha)

theorem coefficient_le {C : Exponent J q → Matrix K K ℝ} (hC : ∀ r, (C r).PosSemidef)
    (r : Exponent J q) : C r ≤ value C 1 := by
  rw [value_one]
  exact Finset.single_le_sum (f:=C)
    (fun s _ => Matrix.nonneg_iff_posSemidef.mpr (hC s)) (Finset.mem_univ r)

theorem HasPositive.limit {Λ : Type*} {l : Filter Λ} [l.NeBot] {S : Set (J → ℝ)}
    {F : Λ → (J → ℝ) → Matrix K K ℝ} {G : (J → ℝ) → Matrix K K ℝ}
    (hs : ∀ a : Positive J, a.val ∈ S)
    (h : ∀ n, HasPositive q S (F n))
    (ht : ∀ a ∈ S, Tendsto (fun n => F n a) l (𝓝 (G a))) :
    HasPositive q S G := by
  choose C hC he using h
  obtain ⟨D,hD,hd⟩ := limit_coefficients (C:=C) (l:=l) (f:=G) hs
    (fun a ha => (ht a ha).congr' (Eventually.of_forall fun n => (he n ha).symm))
  refine ⟨D,fun r => Matrix.nonneg_iff_posSemidef.mp (ge_of_tendsto (hD r) ?_),hd⟩
  exact Eventually.of_forall fun n => Matrix.nonneg_iff_posSemidef.mpr (hC n r)

open Compound

variable {I L : Type*} [LinearOrder I] [LinearOrder L] [Fintype I] [Fintype L] {p : ℕ}

theorem smooth_density (h : p+q = Fintype.card I)
    {D : L → Matrix I I ℝ} (hD : ∀ j, (D j).PosSemidef) :
    HasPositive q univ (fun a : L → ℝ => cofactor h (∑ j, a j • D j)) := by
  obtain ⟨C,hC⟩ := density_words h hD
  let w (s : Idx (L ×ₗ I) q) (i : Fin q) := (ofLex (pick s i)).1
  let B (s : Idx (L ×ₗ I) q) := vecMulVec (C s) (C s)
  refine ⟨fun r => ∑ i with ofWord (w i) = r, B i,fun r => ?_,fun a _ => ?_⟩
  · apply posSemidef_sum
    intro s _
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star (C s)
  · exact (collect w B a).symm.trans (hC a).symm

end Homogeneous
end Paper
end
