module

public import Paper.Area

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {K L D : Set X} {μ : Measure X} [μ.IsAddHaarMeasure]

local notation "d" => Module.finrank ℝ X

open ConvexVol.Radial Metric SupportSets CutFamily

namespace Area
variable [Nontrivial X]

/-! ## Disintegration by normal with respect to a common measure

The conditional distribution retains the actual position. Multiplication
by the Radon–Nikodym derivative transfers the conditional area from the
individual marginal to the chosen common dominating measure.
-/

open ProbabilityTheory

def marginal (D : Set X) := (law D).fst
instance finite_marginal : IsFiniteMeasure (marginal D) := by unfold marginal;infer_instance

def common (K L D : Set X) := marginal K + marginal L + marginal D

instance finite_common : IsFiniteMeasure (common K L D) := by unfold common;infer_instance

def fiber (σ : Measure X) (D : Set X) (u : X) : Measure X :=
  ENNReal.ofReal (((marginal D).rnDeriv σ u).toReal) • (law D).condKernel u

instance finite_fiber (σ : Measure X) (D : Set X) (u : X) :
    IsFiniteMeasure (fiber σ D u) := Measure.smul_finite _ ENNReal.ofReal_ne_top

variable {σ : Measure X} [IsFiniteMeasure σ]

theorem dominate (K L D : Set X) :
    marginal K ≪ common K L D ∧ marginal L ≪ common K L D ∧ marginal D ≪ common K L D := by
  unfold common
  refine ⟨?_,?_,?_⟩ <;> intro T h <;>
    simp only [Measure.add_apply,add_eq_zero] at h <;> tauto

theorem fiber_integral (σ : Measure X) (D : Set X) (u : X) (f : X → ℝ) :
    (∫ x, f x ∂fiber σ D u) =
      ((marginal D).rnDeriv σ u).toReal * ∫ x, f x ∂(law D).condKernel u := by
  rw [fiber,integral_smul_measure,ENNReal.toReal_ofReal ENNReal.toReal_nonneg,smul_eq_mul]

theorem integral_fiber (h : marginal D ≪ σ) {f : X × X → ℝ} (hf : Integrable f (law D)) :
    (∫ u, ∫ x, f (u,x) ∂fiber σ D u ∂σ) = ∫ z, f z ∂law D := by
  simp_rw [fiber_integral]
  rw [integral_toReal_rnDeriv_mul h]
  exact Measure.integral_condKernel hf

theorem integrable_fiber (h : marginal D ≪ σ) {f : X × X → ℝ} (hf : Integrable f (law D)) :
    Integrable (fun u => ∫ x, f (u,x) ∂fiber σ D u) σ := by
  simp_rw [fiber_integral]
  exact (integrable_toReal_rnDeriv_mul_iff h).mpr hf.integral_condKernel

theorem fiber_ae (h : marginal D ≪ σ) {p : X × X → Prop} (hp : ∀ᵐ z ∂law D, p z) :
    ∀ᵐ u ∂σ, ∀ᵐ x ∂fiber σ D u, p (u,x) := by
  have hh : ∀ᵐ u ∂marginal D, ∀ᵐ x ∂(law D).condKernel u, p (u,x) := by
    apply Measure.ae_ae_of_ae_compProd
    rwa [marginal,Measure.disintegrate]
  have h₁ : ∀ᵐ u ∂σ, (marginal D).rnDeriv σ u ≠ 0 →
      ∀ᵐ x ∂(law D).condKernel u, p (u,x) := by
    rwa [← ae_withDensity_iff (Measure.measurable_rnDeriv _ _),Measure.withDensity_rnDeriv_eq _ _ h]
  filter_upwards [h₁] with u hu
  by_cases he : (marginal D).rnDeriv σ u = 0
  · simp [fiber,he]
  exact Measure.ae_smul_measure (hu he) _

theorem on_face (hd : Window D) (h : marginal D ≪ σ) :
    ∀ᵐ u ∂σ, ∀ᵐ x ∂fiber σ D u, x ∈ face D u :=
  fiber_ae h (p:=fun z => z.2 ∈ face D z.1) ((supported hd).mono fun _ hz => hz.2)

theorem unit (hd : Window D) : ∀ᵐ u ∂marginal D, ‖u‖ = 1 := by
  rw [marginal,Measure.fst,ae_map_iff measurable_fst.aemeasurable
    (isClosed_eq continuous_norm continuous_const).measurableSet]
  exact (supported hd).mono fun _ hz => hz.1

theorem common_unit (hk : Window K) (hl : Window L) (hd : Window D) :
    ∀ᵐ u ∂common K L D, ‖u‖ = 1 := by
  simp only [common,ae_add_measure_iff]
  exact ⟨⟨unit hk,unit hl⟩,unit hd⟩

theorem fiber_surface (hd : Window D) (h : marginal D ≪ σ)
    {f : X → X → ℝ} (hm : Measurable (Function.uncurry f))
    (hf : Integrable (Function.uncurry f) (law D)) :
    (∫ u, ∫ x, f u x ∂fiber σ D u ∂σ) = surface volume D f :=
  (integral_fiber h hf).trans (integral hd hm)

end Area

end Paper
end
