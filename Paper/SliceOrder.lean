module

public import Paper.SliceIntegral
public import Mathlib.MeasureTheory.SetAlgebra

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

namespace Area
open Scalar
variable {m : ℕ} {a b c t s : ℝ}

variable {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {P Q R U V W : Measure E} {T : E → F}

variable {ν : Measure F} {p q r w : F → Measure E}

/-! ## Domination of the joint measures implies almost sure domination of slices -/

namespace Slices

open MeasurableSpace

variable [SigmaFinite ν]

theorem sets (h : Slices T ν P p) (g : Slices T ν P q) {A : Set E}
    (ha : MeasurableSet A) : ∀ᵐ t ∂ν, p t A = q t A := by
  have hm : Measurable (A.indicator (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator ha
  have he := ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
    (μ:=ν) (h.meas _ hm) (g.meas _ hm)
    (fun B hb _ => (h.test _ hm B hb).symm.trans (g.test _ hm B hb))
  simpa only [EventuallyEq,lintegral_indicator ha,setLIntegral_const,one_mul] using he

variable [CountablyGenerated E]

theorem unique (h : Slices T ν P p) (g : Slices T ν P q) [IsFiniteMeasure P] :
    p =ᵐ[ν] q := by
  let C := generateSetAlgebra (countableGeneratingSet E)
  have hC : C.Countable := countable_generateSetAlgebra countable_countableGeneratingSet
  have hc : IsSetAlgebra C := isSetAlgebra_generateSetAlgebra
  have hg : inferInstanceAs (MeasurableSpace E) = generateFrom C := by
    rw [show C = generateSetAlgebra (countableGeneratingSet E) from rfl,
      generateFrom_generateSetAlgebra_eq,generateFrom_countableGeneratingSet]
  have hm (A : Set E) (ha : A ∈ C) : MeasurableSet A := by
    have h' := measurableSet_generateFrom ha
    rwa [← hg] at h'
  have hh : ∀ᵐ t ∂ν, ∀ A ∈ C, p t A = q t A :=
    (ae_ball_iff hC).mpr fun _ ha => h.sets g (hm _ ha)
  filter_upwards [hh,h.finite] with t ht hf
  exact Measure.ext_of_generateFrom_of_iUnion C (fun _ => univ) hg
    (fun _ ha _ hb _ => hc.inter_mem ha hb) (iUnion_const (ι:=ℕ) univ) (fun _ => hc.univ_mem)
    (fun _ => measure_ne_top _ _) ht

theorem le [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : Slices T ν P p) (g : Slices T ν Q q) (ht : Measurable T) (he : P ≤ Q) :
    ∀ᵐ t ∂ν, p t ≤ q t := by
  have hr : Q - P ≪ Q := Measure.absolutelyContinuous_of_le Measure.sub_le
  have hh := (g.weight ht ((Q-P).measurable_rnDeriv Q)).add h
  rw [Measure.withDensity_rnDeriv_eq _ _ hr,Measure.sub_add_cancel_of_le he] at hh
  filter_upwards [g.unique hh] with t heq
  rw [heq]
  exact Measure.le_add_left le_rfl

end Slices

end Area

end Paper
end
