module

public import Paper.JointRoots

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

/-! ## Restricting the joint comparison to a bounded set of slopes -/

theorem Slices.restrict (h : Slices T ν P p) (ht : Measurable T) {O : Set E}
    (ho : MeasurableSet O) : Slices T ν (P.restrict O) (fun t => (p t).restrict O) := by
  have he (μ : Measure E) : μ.withDensity (O.indicator (fun _ => 1)) = μ.restrict O := by
    ext B hb
    rw [withDensity_apply _ hb,lintegral_indicator ho,Measure.restrict_restrict ho,
      setLIntegral_const,one_mul,Measure.restrict_apply hb,inter_comm]
  have hw := h.weight ht ((measurable_const (a:=(1:ℝ≥0∞))).indicator ho)
  simp_rw [he] at hw
  exact hw

theorem RootOrder.scale [IsFiniteMeasure P] [IsFiniteMeasure Q] (h : RootOrder m P Q W)
    (c : ℝ≥0∞) (hc : c ≠ ∞) : RootOrder m (c • P) (c • Q) (c • W) := by
  simpa only [withDensity_const] using h.weight (measurable_const (a:=c)) (fun _ => hc)

end Area

end Paper
end
