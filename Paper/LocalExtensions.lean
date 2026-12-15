module

public import Paper.WeakMinors

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped Pointwise RealInnerProductSpace ContDiff NNReal
noncomputable section
namespace Paper
namespace Minors

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    {n m : ℕ} {f g ψ : X → ℝ} {x v w : X} {C : ℝ≥0}

/-! ## Localizing the weak convergence statement

Clamp each Lipschitz extension between translates of one fixed
extension of the limit. This preserves the prescribed values on
the compact set and gives uniform convergence on the whole space. -/

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
variable {K : Set X} {u : ℕ → X → ℝ}

theorem clamp (hf : LipschitzWith C f) (hg : LipschitzWith C g) (δ : ℝ) :
    LipschitzWith C (fun x => min (f x + δ) (max (f x - δ) (g x))) := by
  simpa using (hf.add (LipschitzWith.const δ)).min
    ((hf.sub (LipschitzWith.const δ)).max hg)

theorem uniform_extend (hK : IsCompact K) (hf : LipschitzOnWith C f K)
    (hu : ∀ᶠ k in atTop, LipschitzOnWith C (u k) K) (ht : TendstoUniformlyOn u f atTop K) :
    ∃ (g : X → ℝ) (w : ℕ → X → ℝ), LipschitzWith C g ∧ EqOn f g K ∧
      (∀ k, LipschitzWith C (w k)) ∧ (∀ᶠ k in atTop, EqOn (u k) (w k) K) ∧
      TendstoUniformly w g atTop := by
  classical
  obtain ⟨g,hg,hf'⟩ := hf.extend_real
  let δ := fun k => sSup ((fun x => dist (f x) (u k x)) '' K)
  have hd (k) : 0 ≤ δ k :=
    Real.sSup_nonneg (by rintro _ ⟨x,_,rfl⟩; exact dist_nonneg)
  have he (k) : ∃ v, LipschitzWith C v ∧ (LipschitzOnWith C (u k) K → EqOn (u k) v K) := by
    by_cases hk : LipschitzOnWith C (u k) K
    · obtain ⟨v,hv,hv'⟩ := hk.extend_real
      exact ⟨v,hv,fun _ => hv'⟩
    exact ⟨g,hg,fun h => (hk h).elim⟩
  choose v hv hv' using he
  let w := fun k x => min (g x + δ k) (max (g x - δ k) (v k x))
  refine ⟨g,w,hg,hf',fun k => clamp hg (hv k) _,?_,?_⟩
  · filter_upwards [hu] with k hk
    intro x hx
    have hb : dist (f x) (u k x) ≤ δ k := le_csSup
      (hK.bddAbove_image (fun x hx => (hf.continuousOn x hx).dist (hk.continuousOn x hx)))
      (mem_image_of_mem _ hx)
    rw [Real.dist_eq,abs_le] at hb
    simp only [w,← hf' hx,← hv' k hk hx]
    rw [max_eq_right (by linarith),min_eq_right (by linarith)]
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht _ (half_pos hε)] with k hk
  have hb : δ k ≤ ε/2 := Real.sSup_le (by
    rintro _ ⟨x,hx,rfl⟩; exact (hk x hx).le) (half_pos hε).le
  intro x
  apply lt_of_le_of_lt _ (hb.trans_lt (half_lt_self hε))
  rw [Real.dist_eq,abs_le]
  have h₁ : w k x ≤ g x + δ k := min_le_left _ _
  have h₂ : g x - δ k ≤ w k x := le_min (by linarith [hd k]) (le_max_left _ _)
  constructor <;> linarith

end Minors
end Paper
end
