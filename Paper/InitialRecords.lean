module

public import Paper.LiftedScores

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

open WithLp
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
local notation "mY" => Module.finrank ℝ Y

open Area Side
variable {E : Frame X Y} {Z O : Set X} {p q l : ℝ} {w : X → ℝ}

/-! ## The recorded comparison at Z = 0 -/

variable [Nontrivial Y]

theorem initial (h : E.Lifts (K+L)) (hk : Window K) (hl : Window L) (ho : IsOpen O)
    (hs : 1 < s) (hp : ProjectionInequality p q l j (E.proj '' K) (E.proj '' L) (E.good K O)) :
    Induction E s p q l j K L 0 O := by
  intro m F w hc hn
  have hu := common_unit (E.window hk) (E.window hl) (E.window (hk.add hl))
  obtain ⟨hK,hL,hS⟩ := dominate (E.proj '' K) (E.proj '' L) (E.proj '' (K+L))
  obtain ⟨hP,hQ⟩ := h.summands hk.toSolid hl.toSolid
  have ht := initial_ae h hk hl ho hs hp hK hL hS hu F hn
  obtain ⟨h₁,e₁⟩ := reading_zero hk hP hc MeasurableSet.univ hK s j left F
  obtain ⟨h₂,e₂⟩ := reading_zero hl hQ hc MeasurableSet.univ hL s j right F
  obtain ⟨h₃,e₃⟩ := reading_zero (hk.add hl) h hc MeasurableSet.univ hS s j total F
  obtain ⟨h₄,e₄⟩ := reading_zero hk hP hc ho.measurableSet hK s j left F
  have hi := integral_mono_ae (h₃.add (h₄.const_mul l)) ((h₁.const_mul (1/p)).add
    (h₂.const_mul (1/q))) ht
  simp only [Pi.add_apply] at hi
  rw [integral_add h₃ (h₄.const_mul l),integral_add (h₁.const_mul (1/p)) (h₂.const_mul (1/q)),
    integral_const_mul,integral_const_mul,integral_const_mul,e₁,e₂,e₃,e₄] at hi
  exact hi

end Label

end Paper
end
