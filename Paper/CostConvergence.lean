module

public import Paper.CompactCosts

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Compound

variable {I J K : Type*}
    [Fintype I] [Fintype J] [Fintype K] {p : ℕ}

open scoped MatrixOrder

open MeasureTheory
open scoped ENNReal
variable {A B : Matrix I I ℝ} {H : Matrix I J ℝ} {R : Matrix J I ℝ} {v w : I → ℝ}
    {c : ℝ} {C : ℝ≥0∞}

variable {X : Type*} [LinearOrder I] [LinearOrder J] {S : Set X} {M : X → Matrix I I ℝ} {k : X → ℝ}

/-! ## Dominated convergence with a fixed positive lower bound for the metric -/

variable [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {f : X → Idx I p → ℝ}

def weighted (k : X → ℝ) (M : X → Matrix I I ℝ) (f : X → Idx I p → ℝ) (x : X) :=
  ENNReal.ofReal (k x) * cost (lift p (M x)) (f x)

theorem weighted_meas (hk : Continuous k) (hm : Continuous M) (hf : Measurable f) :
    Measurable (weighted k M f) :=
  hk.measurable.ennreal_ofReal.mul (measurable_cost (M:=fun x => lift p (M x))
    (measurable_lift (M:=M) (fun i j => (hm.matrix_elem i j).measurable) p) hf)

omit [MeasurableSpace X] [BorelSpace X] [TopologicalSpace X] in
theorem weighted_mono {N : X → Matrix I I ℝ} {x : X} (hm : (M x).PosSemidef)
    (h : M x ≤ N x) (k : X → ℝ) (f : X → Idx I p → ℝ) :
    weighted k N f x ≤ weighted k M f x :=
  mul_le_mul_right (cost_enlarge (lift_mono p hm h) _) _

theorem dominated_cost {A : ℕ → X → Matrix I I ℝ} {B : X → Matrix I I ℝ}
    (hs : IsCompact S) (hμ : ∀ᵐ x ∂μ, x ∈ S) (hk : Continuous k) (hm : Continuous M)
    (hp : ∀ x ∈ S, (M x).PosDef) (ha : ∀ i, Continuous (A i))
    (hle : ∀ i, ∀ x ∈ S, M x ≤ A i x) (ht : ∀ᵐ x ∂μ, (B x).PosDef ∧
      Tendsto (fun i => A i x) atTop (𝓝 (B x))) (hf : Measurable f) (hi : MemLp f 2 μ) :
    Tendsto (fun i => ∫⁻ x, weighted k (A i) f x ∂μ) atTop
      (𝓝 (∫⁻ x, weighted k B f x ∂μ)) := by
  obtain ⟨C,hC,h⟩ := compact_cost hs hk hm hp p
  refine tendsto_lintegral_of_dominated_convergence _ (fun i => weighted_meas hk (ha i) hf)
    (fun i => ?_) (finite_square hi hC.le) ?_
  · filter_upwards [hμ] with x hx
    exact (weighted_mono (hp x hx).posSemidef (hle i x hx) k f).trans (h x hx _)
  filter_upwards [hμ,ht] with x hx hB
  have hd (i) : (A i x).PosDef := by
    have ht := (hp _ hx).add_posSemidef (Matrix.nonneg_iff_posSemidef.mp
      (sub_nonneg.mpr (hle i x hx)))
    rwa [add_sub_cancel] at ht
  have hh := charge_limit (F:=fun i => A i x) hB.1 (Eventually.of_forall hd) hB.2
    (tendsto_const_nhds (x:=f x))
  exact ENNReal.Tendsto.const_mul hh (Or.inr ENNReal.ofReal_ne_top)

end Compound
end Paper
end
