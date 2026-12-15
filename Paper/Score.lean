module

public import Paper.Localize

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

namespace Label
open Real Scalar
variable {s : ℝ} {m j : ℕ}

/-! ## Conditional exponential integrals on a face -/

open Area Side

def score (s : ℝ) (j : ℕ) (o : Side) (F : Family X m) (O : Set X) (ν : Measure X) :=
  ∫ x in O, base s j o * value s o F x ∂ν

def order (s p q l : ℝ) (j : ℕ) (O : Set X) (νP νQ νS : Measure X) (F : Family X m) :=
  score s j total F univ νS + l * score s j left F O νP ≤
    1/p * score s j left F univ νP + 1/q * score s j right F univ νQ

def Compare (s p q l : ℝ) (j : ℕ) (O : Set X) (νP νQ νS : Measure X) :=
  ∀ m : ℕ, ∀ F : Family X m, order s p q l j O νP νQ νS F

variable {ν σ : Measure X} [IsFiniteMeasure ν] [IsFiniteMeasure σ] {O : Set X}

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem cont (s : ℝ) (o : Side) (F : Family X m) : Continuous (value s o F) :=
  by
    apply Continuous.finset_sup'_apply
    intro i _
    simp only [logValue]
    fun_prop

theorem score_cont (hd : IsCompact D) (hν : ∀ᵐ x ∂ν, x ∈ D)
    (s : ℝ) (j : ℕ) (o : Side) (m : ℕ) (O : Set X) :
    Continuous (fun F : Family X m => score s j o F O ν) := by
  have he (F : Family X m) : score s j o F O ν = ∫ x in D, base s j o * value s o F x ∂ν.restrict O := by
    apply (setIntegral_eq_integral_of_ae_compl_eq_zero _).symm
    filter_upwards [ae_restrict_of_ae hν] with x hx h
    exact (h hx).elim
  simp_rw [he]
  exact continuous_parametric_integral_of_continuous
    (f:=fun F x => base s j o * value s o F x) (continuous_const.mul (value_cont s o m)) hd

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem normal_value (s : ℝ) (o : Side) {A : X → Family X m} (hA : Continuous A) :
    Continuous (fun p : X × X => value s o (A p.1) p.2) := by
  apply Continuous.finset_sup'_apply
  intro i _
  simp only [logValue]
  cases o <;> simp only [shift] <;> fun_prop

section
variable [Nontrivial X] {w : X → ℝ}

theorem score_integrable (hd : Window D) (h : marginal D ≪ σ) (ho : MeasurableSet O)
    (s : ℝ) (j : ℕ) (o : Side) {A : X → Family X m} (hA : Continuous A) :
    Integrable (fun u => score s j o (A u) O (fiber σ D u)) σ := by
  have hi := Area.continuous_integrable hd (f:=fun p => base s j o * value s o (A p.1) p.2)
    (continuous_const.mul (normal_value s o hA))
  have hj := hi.indicator (measurable_snd ho)
  have he (p : X × X) :
      (Prod.snd ⁻¹' O).indicator (fun p : X × X => base s j o * value s o (A p.1) p.2) p =
      O.indicator (fun x => base s j o * value s o (A p.1) x) p.2 := by
        by_cases hh : p.2 ∈ O <;> simp [hh]
  have hh := integrable_fiber h hj
  simp_rw [he,integral_indicator ho] at hh
  exact hh

theorem score_surface (hd : Window D) (h : marginal D ≪ σ) (ho : MeasurableSet O)
    (s : ℝ) (j : ℕ) (o : Side) {A : X → Family X m} (hA : Continuous A) (hw : Continuous w) :
    (∫ u, w u * score s j o (A u) O (fiber σ D u) ∂σ) =
    surface volume D (fun u => O.indicator (fun x => w u * (base s j o * value s o (A u) x))) := by
  let f := fun (u : X) => O.indicator (fun x => w u * (base s j o * value s o (A u) x))
  let g := fun p : X × X => w p.1 * (base s j o * value s o (A p.1) p.2)
  have hg : Continuous g :=
    (hw.comp continuous_fst).mul (continuous_const.mul (normal_value s o hA))
  have he : Function.uncurry f = (Prod.snd ⁻¹' O).indicator g := by
    ext p
    by_cases hp : p.2 ∈ O <;> simp [Function.uncurry,f,g,hp]
  have hf : Measurable (Function.uncurry f) := by
    rw [he]
    exact hg.measurable.indicator (measurable_snd ho)
  have hi : Integrable (Function.uncurry f) (law D) := by
    rw [he]
    exact (Area.continuous_integrable hd hg).indicator (measurable_snd ho)
  rw [← fiber_surface hd h hf hi]
  simp only [f,integral_indicator ho,integral_const_mul,score]

end

end Label

end Paper
end
