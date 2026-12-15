module

public import Paper.CycleTransport

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace DeRham
open ContinuousAlternatingMap
open scoped ContDiff
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {p k : ℕ} {S U : Set X} {x y z : X}

namespace Current
variable {A B : Current X p}

/-! ## Moving a reduced cycle by a smooth map -/

variable [FiniteDimensional ℝ X] {f : X → Y}

def push (f : X → Y) (hf : ContDiff ℝ ∞ f) (A : Current X p) : Current Y p :=
  A.comp (pull f hf)

theorem Cycle.pushforward (h : A.Cycle) (hf : ContDiff ℝ ∞ f) : (push f hf A).Cycle := by
  cases p with
  | zero =>
    have he : pull f hf (one Y) = one X := by
      apply Subtype.ext
      funext x
      ext v
      rfl
    change A (pull f hf (one Y)) = 0
    rw [he]
    exact h
  | succ p =>
    intro a
    change A (pull f hf (exterior a)) = 0
    rw [← exterior_pull]
    exact h _

theorem BoundedOn.pushforward (h : A.BoundedOn S) (hs : IsCompact S) (hf : ContDiff ℝ ∞ f) :
    (push f hf A).BoundedOn (f '' S) := by
  obtain ⟨M,hM,h⟩ := h
  obtain ⟨R,hR⟩ := hs.exists_bound_of_continuousOn (hf.continuous_fderiv (by simp)).continuousOn
  refine ⟨M * |R|^p,by positivity,fun a c hc ha => ?_⟩
  rw [mul_assoc]
  apply h _ _ (by positivity)
  intro x hx
  rw [pull_apply,mul_comm]
  apply (norm_compContinuousLinearMap_le _ _).trans
  rw [Fintype.card_fin]
  exact mul_le_mul (ha _ (mem_image_of_mem _ hx))
    (pow_le_pow_left₀ (norm_nonneg _) ((hR _ hx).trans (le_abs_self _)) _)
    (by positivity) hc

end Current

end DeRham
end Paper
end
