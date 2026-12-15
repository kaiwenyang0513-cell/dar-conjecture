module

public import Paper.UniformNormals

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

open ConvexVol.Radial Metric SupportSets CutFamily
open scoped ContDiff
open Sections Sections.SmoothBody Matrix Module
open scoped Matrix.Norms.Operator MatrixOrder
namespace NormalChart
variable {X Y I : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [LinearOrder I] [Fintype I]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] {K L D : Set Y} {i j : I} {x v : X}
    {s t r : ℝ} {z : ℝ × X} {u w : Y}
variable {N : NormalChart X Y I}

open WithLp
variable {R : NormalChart X Y I} {a b c : ℝ} {p : ℕ} {A U : Set X} {y : Y}

variable (R : NormalChart X Y I)

variable [Nontrivial Y]

open Compound RegularGauge
variable {B C η δ : ℝ} {n : ℕ}

open Equality Windows
variable {R} {P Z : ℕ → Set Y} {q : ℕ → X} {H : ℝ≥0∞}

open DeRham Bochner.Minimum Quadratic
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] [Nonempty I]
    {Q : Periods X p} {S W : Set X} {β : X → Idx I p → ℝ} {α : Smooth X p}

/-! ## Putting an almost everywhere limit in the weak class -/

omit [Nontrivial Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] [Nonempty I] in
theorem bounded_trials {g : ℕ → Smooth X p} (hc : IsCompact (closure U))
    (ho : IsOpen U) (hm : Measurable β) (hr : ∀ i, Q.represents U (g i))
    (hb : ∀ i, ∀ x ∈ U, ‖R.field (g i) x‖ ≤ C)
    (ht : ∀ᵐ x ∂volume, Tendsto (fun i => R.field (g i) x) atTop (𝓝 (β x))) :
    R.Member Q U β := by
  let μ := volume.restrict U
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (lt_of_le_of_lt (measure_mono subset_closure) hc.measure_lt_top).ne
  have hh (i : ℕ) : ∀ᵐ x ∂μ, ‖R.field (g i) x‖ ≤ C :=
    (ae_restrict_mem ho.measurableSet).mono fun x hx => hb i x hx
  have he : ∀ᵐ x ∂μ, ‖β x‖ ≤ C := by
    filter_upwards [ae_restrict_of_ae ht,ae_all_iff.mpr hh] with x hx hi
    exact le_of_tendsto hx.norm (Eventually.of_forall hi)
  have hf : MemLp β 2 μ := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
    (Integrable.of_bound (hm.norm.pow_const _).aestronglyMeasurable (C^2) (he.mono
      fun x hx => by rw [Real.norm_of_nonneg (sq_nonneg _)];exact pow_le_pow_left₀ (norm_nonneg _) hx 2))
  have hu (i) : MemLp (R.field (g i)) 2 μ :=
    (memLp_two_iff_integrable_sq_norm (R.field_continuous (g i)).aestronglyMeasurable).mpr
      ((((R.field_continuous (g i)).norm.pow 2).continuousOn.integrableOn_compact hc).mono_set
        subset_closure)
  have ha : Small μ (fun i => β - R.field (g i)) := by
    refine ⟨fun i => hf.sub (hu i),?_⟩
    let F (i : ℕ) (x : X) := ‖(β - R.field (g i)) x‖^2
    have hl : Tendsto (fun i => ∫ x, F i x ∂μ) atTop (𝓝 (∫ _ : X, (0:ℝ) ∂μ)) := by
      apply tendsto_integral_of_dominated_convergence (fun _ => (C+C)^2)
      · exact fun i => (Quadratic.integrable (hf.sub (hu i))).aestronglyMeasurable
      · exact integrable_const _
      · intro i
        filter_upwards [he,hh i] with x hx hi
        unfold F
        rw [Real.norm_of_nonneg (sq_nonneg _),Pi.sub_apply]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add hx hi)) 2
      filter_upwards [ae_restrict_of_ae ht] with x hx
      simpa only [F,Pi.sub_apply,sub_self,norm_zero,zero_pow two_ne_zero] using!
        ((tendsto_const_nhds (x:=β x)).sub hx).norm.pow 2
    rw [integral_zero] at hl
    exact hl
  refine ⟨hm,hf,fun W hw _ hi => ⟨g,fun i => ⟨fun x hx => (hr i).1 x
    (hi (subset_closure hx)),(hr i).2⟩,?_⟩⟩
  have hw' := ha.restrict W
  rwa [show μ = volume.restrict U from rfl,Measure.restrict_restrict hw.measurableSet,
    inter_eq_left.mpr (subset_closure.trans hi)] at hw'

end NormalChart
end Paper
end
