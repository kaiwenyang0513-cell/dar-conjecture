module

public import Paper.WholeMark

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

/-! ## From the four localized measures to the margin needed by transport -/

open Cells Label Label.Side

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {F G O : Set E} {f g v : E → ℝ} {ν : Measure E} [ν.IsAddHaarMeasure]

def labels {m : ℕ} (L : Fin (m+1) → E →L[ℝ] ℝ) (a b : Fin (m+1) → ℝ) :
    Family E m := fun i => (L i,a i,b i)

omit [FiniteDimensional ℝ E] [ν.IsAddHaarMeasure] in
theorem chart_scales (hs : 1 < s) (hl : 0 ≤ L₁) (hf : Patch F f) (hg : Patch G g)
    (hv : Patch (F+G) v) (ho : IsOpen O) (hO : O ⊆ F)
    (hc : Compare s p q L₁ 0 O (Patch.law ν F f) (Patch.law ν G g) (Patch.law ν (F+G) v))
    {m : ℕ} (L : Fin (m+1) → E →L[ℝ] ℝ) (a b : Fin (m+1) → ℝ) :
    Scales s ((∫ x in F, tilted f 1 L a x ∂ν)/p-L₁*(∫ x in O, tilted f 1 L a x ∂ν))
      ((∫ y in G, tilted g (s-1) L b y ∂ν)/q)
      (∫ z in F+G, tilted v ((s-1)/s) L (a+b) z ∂ν) := by
  have h₀ := compare_scales hc hs hl (labels L a b) le_rfl
  rw [hf.law_int,hg.law_int,hv.law_int,hf.law_set ν ho.measurableSet,
    inter_eq_self_of_subset_right hO] at h₀
  exact h₀

theorem chart_margin {N : ℕ} [NeZero N] {U : Rotation X N} {m : ℕ}
    (H : Extremal U s K L) (hm : m + Module.finrank ℝ E = d-1)
    (hf : Patch F f) (hg : Patch G g) (hv : Patch (F+G) v)
    (ho : IsOpen O) (hn : O.Nonempty) (hcv : Convex ℝ O) (hO : O ⊆ F)
    (hc : Compare s (p₀ s K L) (q₀ s K L) (L₀ s K L) 0 O
      (Patch.law ν F f) (Patch.law ν G g) (Patch.law ν (F+G) v)) :
    Margin ν O F G f g v s (margin s K L) m := by
  intro j D a b
  have hl := (pos_coefficients H.exponent H.windows.1 H.windows.2).2.2.le
  have he := chart_scales H.exponent.1 hl hf hg hv ho hO hc D a b
  have hb := (hg.tilt (s-1) D b).total_pos ν
  have hs := (hv.tilt ((s-1)/s) D (a+b)).total_pos ν
  have hj := ((hf.cut ho hcv hn hO).tilt 1 D a).total_pos ν
  dsimp only
  rw [hm]
  exact strict_margin H hb hs hj he

end Growth

end Paper
end
