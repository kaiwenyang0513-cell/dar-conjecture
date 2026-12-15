module

public import Paper.SliceOrder
public import Paper.DensePlanes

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

/-! ## Passing from the inequalities on almost every tilt to the joint one -/

theorem SubMass.ac (h : SubMass m P Q R) : R ≪ P+Q := by
  intro A ha
  rw [Measure.add_apply,add_eq_zero] at ha
  apply (Measure.absolutelyContinuous_of_le (h (1/2) (by norm_num)))
  simp [plane,Measure.add_apply,Measure.smul_apply,ha]

theorem Slices.root [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (ht : Measurable T) (hp : Slices T ν P p)
    (hq : Slices T ν Q q) (hw : Slices T ν W w)
    (h : ∀ᵐ t ∂ν, RootOrder m (p t) (q t) (w t)) :
    RootOrder m P Q W := by
  intro R _ hr
  let s := fun t => (p t + q t).withDensity (R.rnDeriv (P+Q))
  have hs : Slices T ν R s := by
    have hh := (hp.add hq).weight ht (R.measurable_rnDeriv (P+Q))
    rwa [Measure.withDensity_rnDeriv_eq _ _ hr.ac] at hh
  have : Nonempty Between := ⟨1/2,by norm_num⟩
  obtain ⟨u,hu⟩ := TopologicalSpace.exists_dense_seq Between
  have hh (n : ℕ) : ∀ᵐ t ∂ν, s t ≤ Area.plane m (u n) (p t) (q t) :=
    hs.le (hp.plane hq m (u n)) ht (hr _ (u n).property)
  have hc : ∀ᵐ t ∂ν, s t ≤ w t := by
    filter_upwards [hp.finite,hq.finite,hs.finite,h,ae_all_iff.mpr hh] with t h₁ h₂ h₃ ht' h'
    exact ht' _ (dense_planes hu h')
  refine Measure.le_iff.mpr fun A ha => ?_
  rw [hs.mass ha,hw.mass ha]
  exact lintegral_mono_ae (hc.mono fun _ he => he A)

end Area

end Paper
end
