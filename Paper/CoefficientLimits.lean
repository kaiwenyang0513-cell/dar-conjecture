module

public import Paper.PositiveGrid

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Homogeneous

variable {J : Type*} [Fintype J] [DecidableEq J] {q : ℕ}
    {M : Type*} [AddCommGroup M] [Module ℝ M]

/-! ## Coefficient limits from convergence on the positive cone -/

variable {Λ : Type*} {l : Filter Λ} [TopologicalSpace M] [ContinuousAdd M]
    [ContinuousSMul ℝ M] {C : Λ → Exponent J q → M}

theorem limit_at (r : Exponent J q) {f : Positive J → M}
    (h : ∀ a : Positive J, Tendsto (fun n => value (C n) a.val) l (𝓝 (f a))) :
    ∃ x, Tendsto (fun n => C n r) l (𝓝 x) := by
  obtain ⟨c,hc⟩ := interpolate (M:=M) r
  refine ⟨∑ a ∈ c.support, c a • f a, ?_⟩
  simp_rw [← hc (C _)]
  exact tendsto_finsetSum _ fun a _ => (h a).const_smul _

theorem limit_all {D : Exponent J q → M} (h : ∀ r, Tendsto (fun n => C n r) l (𝓝 (D r)))
    (a : J → ℝ) : Tendsto (fun n => value (C n) a) l (𝓝 (value D a)) := by
  unfold value
  exact tendsto_finsetSum _ fun r _ => (h r).const_smul _

theorem limit_coefficients [T2Space M] [l.NeBot] {S : Set (J → ℝ)} {f : (J → ℝ) → M}
    (hs : ∀ a : Positive J, a.val ∈ S)
    (h : ∀ a ∈ S, Tendsto (fun n => value (C n) a) l (𝓝 (f a))) :
    ∃ D : Exponent J q → M, (∀ r, Tendsto (fun n => C n r) l (𝓝 (D r))) ∧
      EqOn (value D) f S := by
  choose D hD using fun r => limit_at (C:=C) (l:=l) r
    (f:=fun a => f a.val) (fun a => h _ (hs a))
  exact ⟨D,hD,fun a ha => tendsto_nhds_unique (limit_all hD a) (h a ha)⟩

end Homogeneous
end Paper
end
