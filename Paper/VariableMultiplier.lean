module

public import Paper.MeanSquareDensity

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Quadratic
open scoped ContDiff
variable {X Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [MeasurableSpace X] {μ : Measure X} {f g : X → Y} {a : ℕ → X → Y} {b : ℕ → X → Z}

/-! ## Bounded coefficients in mean square convergence -/

variable {L : X → Y →L[ℝ] Z} {C : ℝ}

theorem multiply (hf : MemLp f 2 μ) (hl : AEStronglyMeasurable L μ)
    (hb : ∀ᵐ x ∂μ, ‖L x‖ ≤ C) : MemLp (fun x => L x (f x)) 2 μ := by
  refine hf.of_le_mul (c:=C) ?_ ?_
  · have hc : Continuous (fun p : (Y →L[ℝ] Z) × Y => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    exact hc.comp_aestronglyMeasurable (hl.prodMk hf.aestronglyMeasurable)
  filter_upwards [hb] with x hx
  exact (L x).le_of_opNorm_le hx _

theorem Small.multiply (h : Small μ a) (hl : AEStronglyMeasurable L μ)
    (hb : ∀ᵐ x ∂μ, ‖L x‖ ≤ C) : Small μ (fun n x => L x (a n x)) := by
  refine ⟨fun n => Quadratic.multiply (h.1 n) hl hb,?_⟩
  have hh := h.2.const_mul (C^2)
  rw [mul_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => pos _ _)
  intro n
  exact size_mono (h.1 n) (hb.mono fun x hx => (L x).le_of_opNorm_le hx _)

variable [TopologicalSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]

theorem apply_compact (hf : MemLp f 2 μ) (hl : Continuous L) (hk : HasCompactSupport L) :
    MemLp (fun x => L x (f x)) 2 μ := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hl
  exact multiply hf hl.aestronglyMeasurable (Eventually.of_forall hC)

theorem Small.apply_compact (h : Small μ a) (hl : Continuous L) (hk : HasCompactSupport L) :
    Small μ (fun n x => L x (a n x)) := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hl
  exact h.multiply hl.aestronglyMeasurable (Eventually.of_forall hC)

end Quadratic
end Paper
end
