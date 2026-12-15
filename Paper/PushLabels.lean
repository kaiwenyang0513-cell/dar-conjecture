module

public import Paper.MovingFace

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

namespace Growth
open Scalar Real
variable {s a b c p q L₁ A B C J δ γ t : ℝ} {n l : ℕ}

/-! ## Reading the localized comparison in projected coordinates -/

open Label Label.Side

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (proj : X →L[ℝ] E) {m : ℕ}

def pull (proj : X →L[ℝ] E) (f : Family E m) : Family X m :=
  fun i => ((f i).1.comp proj,(f i).2)

omit [FiniteDimensional ℝ X] in
theorem projected_score (w : ℝ≥0∞) (s : ℝ) (j : ℕ) (o : Side)
    (f : Family E m) {O : Set E} (ho : MeasurableSet O) (ν : Measure X) :
    Label.score s j o f O (w • ν.map proj) =
      w.toReal * Label.score s j o (pull proj f) (proj ⁻¹' O) ν := by
  have hc : Continuous (fun y => Label.base s j o * value s o f y) :=
    continuous_const.mul (Label.cont _ _ _)
  rw [Label.score,Measure.restrict_smul,integral_smul_measure,smul_eq_mul,
    setIntegral_map ho hc.aestronglyMeasurable proj.continuous.aemeasurable]
  rfl

omit [FiniteDimensional ℝ X] in
theorem projected_compare {O : Set E} (ho : MeasurableSet O)
    {M : Set X} {ν₁ ν₂ ν₃ : Measure X}
    (he : proj ⁻¹' O =ᵐ[ν₁] M)
    (h : Compare s p q L₁ 0 M ν₁ ν₂ ν₃) (w : ℝ≥0∞) :
    Compare s p q L₁ 0 O (w • ν₁.map proj) (w • ν₂.map proj) (w • ν₃.map proj) := by
  intro m f
  have hh := mul_le_mul_of_nonneg_left (h m (pull proj f)) (ENNReal.toReal_nonneg (a:=w))
  unfold Label.order at hh ⊢
  rw [projected_score proj w s _ _ f MeasurableSet.univ,
    projected_score proj w s _ _ f ho,projected_score proj w s _ _ f MeasurableSet.univ,
    projected_score proj w s _ _ f MeasurableSet.univ,preimage_univ]
  have hm : Label.score s 0 left (pull proj f) (proj ⁻¹' O) ν₁ = Label.score s 0 left (pull proj f) M ν₁ :=
    setIntegral_congr_set he
  rw [hm]
  linarith only [hh]

end Growth

end Paper
end
