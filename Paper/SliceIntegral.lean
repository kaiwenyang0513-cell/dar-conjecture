module

public import Paper.RootDensities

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

/-! ## Joint measures in the tilt parameter

The equality is imposed on every measurable set of parameters. Testing
by functions on the slope space avoids choosing a separate product
coordinate system for the space of labels. -/

structure Slices (T : E → F) (ν : Measure F) (P : Measure E) (p : F → Measure E) : Prop where
  meas : ∀ f : E → ℝ≥0∞, Measurable f → Measurable (fun t => ∫⁻ y, f y ∂p t)
  test : ∀ f : E → ℝ≥0∞, Measurable f → ∀ A, MeasurableSet A →
    ∫⁻ y in T ⁻¹' A, f y ∂P = ∫⁻ t in A, ∫⁻ y, f y ∂p t ∂ν

namespace Slices

theorem add (h : Slices T ν P p) (g : Slices T ν Q q) :
    Slices T ν (P+Q) (fun t => p t + q t) := by
  constructor
  · intro f hf
    simp only [lintegral_add_measure]
    exact (h.meas f hf).add (g.meas f hf)
  intro f hf A ha
  simp only [Measure.restrict_add,lintegral_add_measure,h.test f hf A ha,g.test f hf A ha,
    lintegral_add_left (h.meas f hf)]

theorem scale (h : Slices T ν P p) (c : ℝ≥0∞) :
    Slices T ν (c • P) (fun t => c • p t) := by
  constructor
  · intro f hf
    simp only [lintegral_smul_measure]
    exact measurable_const.mul (h.meas f hf)
  intro f hf A ha
  simp only [Measure.restrict_smul,lintegral_smul_measure,h.test f hf A ha,
    smul_eq_mul,lintegral_const_mul _ (h.meas f hf)]

theorem weight (h : Slices T ν P p) (ht : Measurable T) {g : E → ℝ≥0∞}
    (hg : Measurable g) :
    Slices T ν (P.withDensity g) (fun t => (p t).withDensity g) := by
  constructor
  · intro f hf
    simp only [lintegral_withDensity_eq_lintegral_mul _ hg hf]
    exact h.meas _ (hg.mul hf)
  intro f hf A ha
  simp only [lintegral_withDensity_eq_lintegral_mul _ hg hf,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hg hf (ht ha)]
  exact h.test _ (hg.mul hf) _ ha

theorem plane (h : Slices T ν P p) (g : Slices T ν Q q) (m : ℕ) (a : ℝ) :
    Slices T ν (Area.plane m a P Q) (fun t => Area.plane m a (p t) (q t)) :=
  (h.scale _).add (g.scale _)

theorem mass (h : Slices T ν P p) {A : Set E} (ha : MeasurableSet A) :
    P A = ∫⁻ t, p t A ∂ν := by
  simpa only [preimage_univ,Measure.restrict_univ,lintegral_indicator ha,
    setLIntegral_const,one_mul] using h.test (A.indicator (fun _ => 1))
      (measurable_const.indicator ha) univ MeasurableSet.univ

theorem finite (h : Slices T ν P p) [IsFiniteMeasure P] : ∀ᵐ t ∂ν, IsFiniteMeasure (p t) := by
  have hm : Measurable fun t => p t univ := by
    simpa using h.meas (fun _ => 1) measurable_const
  exact (ae_lt_top hm ((h.mass MeasurableSet.univ).symm ▸ measure_ne_top P univ)).mono fun _ ht => ⟨ht⟩

end Slices

end Area

end Paper
end
