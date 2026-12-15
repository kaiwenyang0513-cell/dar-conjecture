module

public import Paper.GaugeHessian
public import Paper.TensorDerivative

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

variable [MeasurableSpace X] [BorelSpace X]

/-! ## Hessian convergence for the rotational part of the regularization -/

variable [Nontrivial X]

theorem avg_derivative (hd : Window D) (hp : Padded D a) (hx : x ≠ 0) (n : ℕ) :
    fderiv ℝ (avg e n (rate D)) x =
      (Twist.scalar X).step.smear e n (fderiv ℝ (rate D)) x := by
  obtain ⟨_,C,_,_,_,_,hl⟩ := radius_bounds hd
  rw [← Twist.smear_scalar]
  exact (Twist.scalar X).smear_derivative e (C:=C)
    (fun _ _ => (rate_continuous hd).continuousAt) (fun y z _ _ => hl y z) hx
    (Eventually.of_forall fun g => (Gauge.derivative hd hp
      (norm_ne_zero_iff.mp ((act_norm g⁻¹ x).trans_ne (norm_ne_zero_iff.mpr hx)))).differentiableAt) n

theorem avg_hess (hd : Window D) (hp : Padded D a) :
    ∀ᵐ x ∂directions X, ∀ n : ℕ, hess (avg e n (rate D)) x =
      (Twist.scalar X).step.step.smear e n (hess (rate D)) x := by
  obtain ⟨C,hC,h⟩ := derivative_ratio hd hp
  filter_upwards [Twist.ae_rotated (measurableSet_of_differentiableAt ℝ _) (twice_ae hd hp),
    unit_ae] with x hx hu
  have hn := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  have hc (u : X) (hu : u ≠ 0) : ContinuousAt (fderiv ℝ (rate D)) u :=
    ((Gauge.C1 hd hp).contDiffAt (eventually_ne_nhds hu)).continuousAt_fderiv one_ne_zero
  intro n
  have he : fderiv ℝ (avg e n (rate D)) =ᶠ[𝓝 x]
      (Twist.scalar X).step.smear e n (fderiv ℝ (rate D)) :=
    (eventually_ne_nhds hn).mono fun y hy => avg_derivative e hd hp hy n
  rw [hess,he.fderiv_eq]
  refine (Twist.scalar X).step.smear_derivative e (C:=C/‖x‖) hc ?_ hn hx n
  intro y z hy hz
  rw [← hz]
  exact h _ _ (norm_ne_zero_iff.mp (hz.trans_ne (norm_ne_zero_iff.mpr hn))) hy

theorem hess_subsequence (hd : Window D) (hp : Padded D a) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂directions X,
      Tendsto (fun i => hess (avg e (φ i) (rate D)) x) atTop (𝓝 (hess (rate D) x)) := by
  obtain ⟨C,hC⟩ := hess_bound hd hp
  obtain ⟨φ,hφ,hs⟩ := (Twist.scalar X).step.step.smear_subsequence e
    (measurable_fderiv ℝ (fderiv ℝ (rate D))) hC
  refine ⟨φ,hφ,?_⟩
  filter_upwards [hs,avg_hess e hd hp] with x hx he
  exact hx.congr (fun i => (he (φ i)).symm)

end RegularGauge
end Sections
end Paper
end
