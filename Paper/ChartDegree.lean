module

public import Paper.CycleTransport
public import Paper.HighDegree

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace DeRham
open ContinuousAlternatingMap
open scoped ContDiff
variable {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {p k : ℕ} {S U : Set X} {x y z : X}

/-! ## Vanishing of pairings in top and higher degrees in one global chart -/

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

theorem Detected.lt_of_chart {f : X → Y} {g : Y → X}
    (h : Detected p S U) (hd : 0 < Module.finrank ℝ Y) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hi : ∀ x ∈ S, ∀ t ∈ Icc (0:ℝ) 1, x + t • (g (f x)-x) ∈ U) :
    p < Module.finrank ℝ Y := by
  cases p with
  | zero => exact hd
  | succ p =>
    by_contra! hh
    obtain ⟨a,T,ha,ht,hb,hp⟩ := h
    obtain ⟨b,he⟩ := top_exact hh (pull g hg a)
    have hm := ht.straight hb ha (hg.comp hf) hi
    change ∀ w : Smooth X p, T (exterior w) = 0 at ht
    rw [pull_comp hf hg,he,← exterior_pull hf,ht] at hm
    exact hp.ne hm

end DeRham
end Paper
end
