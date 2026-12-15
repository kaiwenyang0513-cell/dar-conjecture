module

public import Paper.InverseConvex

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Compound

variable {I J K : Type*} [LinearOrder I] [LinearOrder J] [LinearOrder K]
    [Fintype I] [Fintype J] [Fintype K] {p : ℕ}

open scoped MatrixOrder

/-! ## Exterior energy on a section, including zero eigenvalues -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    {A : E → Matrix I I ℝ}

theorem energy_zero (A : Matrix I I ℝ) :
    energy A (0 : Idx I p → ℝ) = 0 := by simp [energy,eval]

theorem energy_degree_zero (A : Matrix I I ℝ) (ω : Idx I 0 → ℝ) :
    energy A ω = ω ⬝ᵥ ω := by
  have hu : lift 0 A = lift 0 (1 : Matrix I I ℝ) := by
    ext i j
    rw [entry,entry]
    congr 1
    ext k
    exact Fin.elim0 k
  rw [energy,eval,hu,one,one_mulVec]

theorem above_rank (hp : Fintype.card I < p) (A : Matrix I I ℝ) (ω : Idx I p → ℝ) :
    energy A ω = 0 := by
  have hz : ω = 0 := by
    funext s
    exact False.elim (hp.not_ge (s.property ▸ (Finset.card_le_univ s.val)))
  rw [hz,energy_zero]

theorem Mixing.log_pd (hc : Convex ℝ S) (hd : ∀ x ∈ S, (A x).PosDef)
    (h : Mixing S A) {ω : Idx I p → ℝ} (hw : ω ≠ 0) :
    ConvexOn ℝ S fun x => Real.log (energy (A x) ω) := by
  refine convexOn_iff_forall_pos.mpr ⟨hc,?_⟩
  intro x hx y hy a b ha hb hab
  exact (h hx hy ha hb hab).energy_log (hd x hx) (hd y hy)
    (hd _ (hc hx hy ha.le hb.le hab)) hw ha hb hab

theorem Mixing.energy_dichotomy (ho : IsOpen S) (hc : Convex ℝ S)
    (hd : ∀ x ∈ S, (A x).PosSemidef) (h : Mixing S A) (ω : Idx I p → ℝ) :
    (∀ x ∈ S, energy (A x) ω = 0) ∨
      ((∀ x ∈ S, 0 < energy (A x) ω) ∧ ConvexOn ℝ S fun x => Real.log (energy (A x) ω)) := by
  by_cases hn : S.Nonempty
  · obtain ⟨r,N,M,_,hm,hr⟩ := h.compress ho hn hd
    let η := lift p Nᵀ *ᵥ ω
    have he (x) (hx : x ∈ S) : energy (A x) ω = energy (M * A x * Mᵀ) η := by
      have hu := energy_congruence (M * A x * Mᵀ) Nᵀ ω
      rwa [transpose_transpose,(hr x hx).2] at hu
    by_cases hw : η = 0
    · left
      intro x hx
      rw [he x hx,hw,energy_zero]
    · right
      constructor
      · intro x hx
        rw [he x hx]
        exact energy_pos (hr x hx).1 hw
      · exact (hm.log_pd hc (fun x hx => (hr x hx).1) hw).congr
          fun x hx => congrArg Real.log (he x hx).symm
  · exact Or.inl fun x hx => False.elim (hn ⟨x,hx⟩)

end Compound
end Paper
end
