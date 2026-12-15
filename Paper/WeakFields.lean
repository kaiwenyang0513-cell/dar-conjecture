module

public import Paper.WeakSelection

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Quadratic

open WithLp
variable {X I : Type*} [MeasurableSpace X] {μ : Measure X} [Fintype I]
    {a b : ℕ → X → I → ℝ} {f g : X → I → ℝ} {C : ℝ} {φ : ℕ → ℕ}

/-! ## A common subsequence for all coefficients and all square integrable tests -/

structure Weak (μ : Measure X) (a : ℕ → X → I → ℝ) (f : X → I → ℝ) : Prop where
  measurable : Measurable f
  limit : MemLp f 2 μ
  each : ∀ n, MemLp (a n) 2 μ
  bounded : ∃ C, ∀ n, size μ (a n) ≤ C
  tests : ∀ g : X → I → ℝ, MemLp g 2 μ →
    Tendsto (fun n => ∫ x, a n x ⬝ᵥ g x ∂μ) atTop (𝓝 (∫ x, f x ⬝ᵥ g x ∂μ))

theorem represent (v : Lp (EuclideanSpace ℝ I) 2 μ) :
    ∃ f : X → I → ℝ, Measurable f ∧ ∃ h : MemLp f 2 μ, vector f h = v := by
  let E := (euclid I).symm
  have hm : MemLp (E ∘ v) 2 μ := E.toContinuousLinearMap.comp_memLp v
  refine ⟨E ∘ v,E.continuous.measurable.comp (Lp.stronglyMeasurable v).measurable,hm,?_⟩
  apply Lp.ext
  filter_upwards [(euclid_mem hm).coeFn_toLp] with x hx
  exact hx.trans ((euclid I).apply_symm_apply _)

theorem extract [IsSeparable μ] (h : ∀ᶠ n in atTop, MemLp (a n) 2 μ ∧ size μ (a n) ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f, Weak μ (a ∘ φ) f := by
  have : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  let k (i : ℕ) := m+i
  have hk : StrictMono k := fun i j hij => Nat.add_lt_add_left hij _
  have he (i : ℕ) := hm (k i) (Nat.le_add_right _ _)
  obtain ⟨v,φ,hφ,ht⟩ := weak_subseq (v:=fun i => vector (a (k i)) (he i).1)
    (fun i => vector_bound (he i).1 (he i).2)
  obtain ⟨f,hf,hl,rfl⟩ := represent v
  refine ⟨k ∘ φ,hk.comp hφ,f,hf,hl,fun n => (he (φ n)).1,⟨C,fun n => (he (φ n)).2⟩,?_⟩
  intro g hg
  have hu := ht (vector g hg)
  simp only [inner_vector] at hu
  exact hu

theorem component (hf : MemLp f 2 μ) (i : I) : MemLp (fun x => f x i) 2 μ :=
  hf.of_le ((continuous_apply i).comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun _ => norm_le_pi_norm _ _)

end Quadratic
end Paper
end
