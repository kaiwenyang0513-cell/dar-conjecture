module

public import Paper.FaceEstimates

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Cells
open Real Scalar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} {L : ι → E →L[ℝ] ℝ} {a b : ι → ℝ} {i j : ι} {x y : E}
    {r s : ℝ} {S : Set E}

variable {f g : E → ℝ} {J F G : Set E} {η : ℝ} {m k : ℕ}

open Triangle Growth
variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {φ u v w : E → ℝ}
    {δ ε α β : ℝ} {n l p : ℕ} {D : E → E → ℝ}

/-! ## The finite-net estimate and passage to exact tangents -/

namespace Estimates

variable (h : Estimates μ J F G f g v u w φ D s δ α β n l p)
include h

theorem integrated (P : Partition μ J φ η m) (R : P.Matching F G f g u s) (hη : 0 ≤ η) :
    (∫ z in J, u z ∂μ)*α^l +
      (∫ z in J, u z ∂μ)*(β*α^(l-1))*((l:ℝ)+δ-η*Metric.diam F) ≤
    ∫ z in α • J+β • G, w z ∂μ := by
  have h₁ : Patch F R.first := h.left.tilt _ _ _
  have h₃ : Patch (F+G) (R.sumLabel v) := h.total.tilt _ _ _
  have h₄ := h₁.cut h.source.open_set h.source.convex h.source.nonempty h.sub
  have hp := h.source.total_pos μ
  have hβ := h.beta
  have hα := h.alpha
  obtain ⟨iF,hF⟩ := R.sum_integral h.source.open_set h.total
  obtain ⟨iH,hH⟩ := R.target_integral h.source.open_set h.target hα hβ
  have hP := P.glue_meas (Q:=R.rate D) (fun i => R.rate_cont i h)
  have ht := (h.source.normalize μ).integrable μ
  refine le_trans ?_ hH
  refine (Growth.mean_rate h.exponent (h₃.total_pos μ) (h₄.total_pos μ) ht
    (h.source.unit_mass μ) iF hF (h₄.integrable μ) rfl hP ?_ (by positivity) iH ?_).2.2
  · filter_upwards [P.cover] with x hx
    obtain ⟨i,hi⟩ := hx
    rw [P.glue_eq _ hi,P.glue_eq _ hi]
    exact R.rate_lower i h hη hi
  · filter_upwards [P.cover] with x hx
    obtain ⟨i,hi⟩ := hx
    rw [P.glue_eq _ hi,P.glue_eq _ hi]
    exact R.time_lower i h hi

theorem projected (hc : ConvexOn ℝ F φ) (hd : ∀ x ∈ F, ContDiffAt ℝ 2 φ x)
    (hj : closure J ⊆ F) :
    (∫ z in J, u z ∂μ) * (α^l + β*α^(l-1)*((l:ℝ)+δ)) ≤
      ∫ z in α • J+β • G, w z ∂μ := by
  have he (η : ℝ) (hη : 0 < η) :
      (∫ z in J, u z ∂μ)*α^l +
      (∫ z in J, u z ∂μ)*(β*α^(l-1))*((l:ℝ)+δ-η*Metric.diam F) ≤
      ∫ z in α • J+β • G, w z ∂μ := by
    obtain ⟨m,⟨P⟩⟩ := partition μ hc h.left.open_set hd h.source.open_set h.source.convex
      h.source.nonempty h.source.bounded.isCompact_closure hj hη
    obtain ⟨R⟩ := P.matching h.exponent.1 h.left h.right h.source
    exact h.integrated P R hη.le
  have ht : Continuous (fun η : ℝ => (∫ z in J, u z ∂μ)*α^l +
      (∫ z in J, u z ∂μ)*(β*α^(l-1))*((l:ℝ)+δ-η*Metric.diam F)) := by fun_prop
  have h₁ := le_of_tendsto ((ht.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
    (eventually_mem_nhdsWithin.mono fun η hη => he η hη)
  rw [mul_add,← mul_assoc]
  simpa only [zero_mul,sub_zero] using h₁

end Estimates

end Cells
end Paper
end
