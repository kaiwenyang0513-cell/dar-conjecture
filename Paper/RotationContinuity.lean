module

public import Paper.RotateTensor

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

open ConvexVol.Radial Metric SupportSets CutFamily
open scoped ContDiff
namespace Sections
namespace RegularGauge
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {K L D : Set X} {u v x y : X} {s t r : ℝ}
variable {a b c d M C B η δ : ℝ} {z : X}

open Rotations
variable {I : Type*} [Fintype I] (e : OrthonormalBasis I ℝ X)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : X → E} {g : GroupOf X} {n : ℕ}

namespace Twist
variable (T : Twist X E)

variable [MeasurableSpace X] [BorelSpace X]

/-! ## Strong continuity in the space of integrable tensors -/

def distance (F : X → E) (g : GroupOf X) :=
  ∫ x, ‖T.spin F x g - F x‖ ∂directions X

theorem spin_integrable (hf : Integrable F (directions X)) (g : GroupOf X) :
    Integrable (fun x => T.spin F x g) (directions X) :=
  (T.op g).integrable_comp (((preserves g⁻¹).integrable_comp hf.aestronglyMeasurable).mpr hf)

theorem distance_bound (hf : Integrable F (directions X)) (hh : Integrable G (directions X))
    (g : GroupOf X) :
    dist (T.distance F g) (T.distance G g) ≤ 2 * ∫ x, ‖F x-G x‖ ∂directions X := by
  have hi := (hf.sub hh).norm
  have hj := ((preserves g⁻¹).integrable_comp hi.aestronglyMeasurable).mpr hi
  have he : (∫ x, ‖F (act g⁻¹ x) - G (act g⁻¹ x)‖ ∂directions X) =
      ∫ x, ‖F x-G x‖ ∂directions X := by
    have h := integral_map (preserves g⁻¹).measurable.aemeasurable
      (f:=fun x => ‖F x-G x‖) (by rw [(preserves g⁻¹).map_eq];exact hi.aestronglyMeasurable)
    rw [(preserves g⁻¹).map_eq] at h
    exact h.symm
  have h₁ := ((T.spin_integrable hf g).sub hf).norm
  have h₂ := ((T.spin_integrable hh g).sub hh).norm
  simp only [Pi.sub_apply,Function.comp_def] at h₁ h₂ hi hj
  rw [distance,distance,dist_eq_norm,← integral_sub h₁ h₂,two_mul]
  apply (norm_integral_le_integral_norm _).trans
  refine le_trans (b:=(∫ x, ‖F (act g⁻¹ x) - G (act g⁻¹ x)‖ + ‖F x-G x‖ ∂directions X)) ?_ ?_
  · refine integral_mono ((h₁.sub h₂).norm) (hj.add hi) fun x => ?_
    rw [Real.norm_eq_abs]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (add_le_add_left (T.spin_bound F G x g) _)
  rw [integral_add hj hi,he]

theorem distance_cont (hf : Integrable F (directions X)) : Continuous (T.distance F) := by
  apply continuous_of_uniform_approx_of_continuous
  intro s hs
  obtain ⟨ε,hε,hs⟩ := Metric.mem_uniformity_dist.mp hs
  obtain ⟨G,hG,hl,hc,hi⟩ := hf.exists_hasCompactSupport_integral_sub_le (by positivity : 0 < ε/3)
  obtain ⟨C,hC⟩ := hG.exists_bound_of_continuous hc
  refine ⟨T.distance G,?_,fun g => hs (show dist (T.distance F g) (T.distance G g) < ε from
    (T.distance_bound hf hi g).trans_lt (by linarith))⟩
  refine continuous_of_dominated (bound:=fun _ => C+C)
    (fun g => ((T.spin_integrable hi g).sub hi).norm.aestronglyMeasurable)
    (fun g => Eventually.of_forall fun x => ?_) (integrable_const _) ?_
  · rw [norm_norm]
    exact (norm_sub_le _ _).trans (add_le_add ((T.bound _ _).trans (hC _)) (hC _))
  exact Eventually.of_forall fun x =>
    ((T.cont.clm_apply (hc.comp ((act_cont.comp continuous_inv).clm_apply
      (continuous_const (y:=x))))).sub continuous_const).norm

end Twist
end RegularGauge
end Sections
end Paper
end
