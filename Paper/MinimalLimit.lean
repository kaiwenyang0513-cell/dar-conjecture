module

public import Paper.MinimalSolution

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Compound
open Matrix Metric Bochner Module
open scoped Matrix.Norms.Operator MatrixOrder ContDiff
variable {I J : Type*} [Fintype I] [Fintype J] {p : ℕ} {c C : ℝ}
    {A B M : Matrix I I ℝ} {v w : I → ℝ}

/-! ## Convergence to the inverse on the image -/

variable [DecidableEq I]

theorem regular_cluster (h : A.PosSemidef) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    (hw : Tendsto (regularSolve A v ∘ φ) atTop (𝓝 w)) : Least A v w := by
  constructor
  · have hc : Continuous fun z => A *ᵥ z := continuous_const.matrix_mulVec continuous_id
    have ht := ((hc.tendsto _).comp hw).add ((Blur.shrink.comp hφ).smul hw)
    rw [zero_smul,add_zero] at ht
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun _ => (regular_eq h v _).symm)
  intro u hu
  have hc : Continuous fun z : I → ℝ => z ⬝ᵥ (z-u) :=
    continuous_id.dotProduct (continuous_id.sub continuous_const)
  exact le_of_tendsto ((hc.tendsto _).comp hw)
    (Eventually.of_forall fun n => regular_min h hu (φ n))

theorem compact_criterion {E : Type*} [TopologicalSpace E] {S : Set E} {u : ℕ → E}
    (hs : IsCompact S) [FirstCountableTopology E] (hb : ∀ n, u n ∈ S) (P : E → Prop)
    (hu : ∀ x y, P x → P y → x = y)
    (hc : ∀ w : E, ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
      Tendsto (u ∘ φ) atTop (𝓝 w) → P w) :
    ∃ w, P w ∧ Tendsto u atTop (𝓝 w) := by
  obtain ⟨w,_,φ,hφ,ht⟩ := hs.tendsto_subseq hb
  have hw := hc w φ hφ.tendsto_atTop ht
  refine ⟨w,hw,?_⟩
  by_contra hn
  obtain ⟨U,hU,hc'⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
  obtain ⟨k,hk,he⟩ := exists_seq_forall_of_frequently hc'
  obtain ⟨z,_,ψ,hψ,hz⟩ := hs.tendsto_subseq (x:=u ∘ k) (fun _ => hb _)
  have heq := hu _ _ hw (hc z (k ∘ ψ) (hk.comp hψ.tendsto_atTop) hz)
  rw [heq] at hU
  obtain ⟨n,hn'⟩ := (hz.eventually hU).exists
  exact he (ψ n) hn'

theorem regular_limit (h : A.PosSemidef) (hv : cost A v ≠ ⊤) :
    ∃ w, Least A v w ∧ Tendsto (regularSolve A v) atTop (𝓝 w) := by
  obtain ⟨y,hy⟩ := (cost_range h).mp hv
  have hc := isCompact_closedBall (0:I → ℝ) (Real.sqrt (y ⬝ᵥ y))
  have hb (n : ℕ) : regularSolve A v n ∈ closedBall (0:I → ℝ) (Real.sqrt (y ⬝ᵥ y)) :=
    mem_closedBall_zero_iff.mpr (regular_bound h hy n)
  exact compact_criterion hc hb (Least A v) (fun _ _ hw hz => hw.unique hz hw.1 hz.1)
    (fun _ _ hf hs => regular_cluster h hf hs)

theorem least_correct (h : A.PosSemidef) (hv : cost A v ≠ ⊤) : Least A v (leastSolve A v) := by
  obtain ⟨w,hw,ht⟩ := regular_limit h hv
  rwa [show leastSolve A v = w from funext fun i =>
    ((continuous_apply i).continuousAt.tendsto.comp ht).limsup_eq]

end Compound
end Paper
end
