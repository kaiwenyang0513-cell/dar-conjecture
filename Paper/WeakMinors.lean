module

public import Paper.MovingTests
public import Paper.LaplaceMinor

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped Pointwise RealInnerProductSpace ContDiff NNReal
noncomputable section
namespace Paper
namespace Minors

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    {n m : ℕ} {f g ψ : X → ℝ} {x v w : X} {C : ℝ≥0}

open ContinuousLinearMap
open scoped Convolution

variable [HasContDiffBump X]

variable {A : ℕ → Fin n → X → ℝ} {F : Fin n → X → ℝ} {L : Fin n → ℝ≥0}
    (V : Fin n → X)

/-! ## Weak star convergence of all differential minors (§5.1) -/

theorem weak (hA : ∀ k i, LipschitzWith (L i) (A k i))
    (hF : ∀ i, LipschitzWith (L i) (F i))
    (ht : ∀ i, TendstoUniformly (fun k => A k i) (F i) atTop) : Weak μ A F V := by
  induction n with
  | zero =>
    intro ψ _
    simp only [minor,Matrix.det_isEmpty]
    exact tendsto_const_nhds
  | succ n ih =>
    apply weak_of_smooth V hA hF
    intro ψ hψ hc
    have hs (j : Fin (n+1)) : Weak μ (fun k => rest (A k)) (rest F) (drop V j) :=
      ih (L:=fun i => L i.succ) _ (fun k i => hA k i.succ) (fun i => hF i.succ)
        (fun i => ht i.succ)
    have hq (j : Fin (n+1)) := weak_vary (drop V j) (hs j) (L:=fun i => L i.succ)
      (fun k i => hA k i.succ) (fun k => (hA k 0).continuous) (hF 0).continuous
      (ht 0) (row_cont V hψ j) (row_compact V hc j)
    simp_rw [fun k => stokes_expansion (μ:=μ) V (hA k) hψ hc,stokes_expansion (μ:=μ) V hF hψ hc]
    exact (tendsto_finsetSum _ fun j _ => hq j).neg

end Minors
end Paper
end
